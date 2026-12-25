import RTS.Accuracy.ErrorOfAverages.AverageErrorAnyStart
import RTS.Bias.ReferenceSamplers.StrongNoiseDirection

/-!
# The error of averages of the mini-batch chain (paper: `thm:averages`)

`Averages` is the statement for a target and a batch as in `thm:minibatch`: with one solution `φ` of the Poisson equation, the
bias coefficient `b` of `thm:minibatch`, and `T = k h`, the average of `f` over the first `k` positions of a chain differs from
`E f` in `L²` by at most

* `(2 γ E|∇_v φ|² / T)^(1/2) + (2 / T) (E φ²)^(1/2) + h² |b| + C (h / √T + h / T + h³)` for a stationary start,
* `(2 γ E|∇_v φ|² / T)^(1/2) + h² |b| + C B₀ (1 / T + h / √T + h³)` for a start with `∫ exp (θ N) ≤ B₀`, for every `θ > 0`.

`averages` proves it for every target of `thm:minibatch` (`MinibatchInstances.Good`) on which a nonnegative continuous function
with the symmetry of the target and with mean zero vanishes (`Full`), and `space` on the whole space.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgSpace

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances ExplGrad TavgExpand TavgChain TavgPack TavgMain
open CutSharp (BatchP small small_eq small_pK noiseP)
open NfxBias (One Order2 everyS)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section statement

variable {β : Type*} [Fintype β] [MeasurableSpace β]

/-- **The statement of the theorem.** `N` measures growth, `pr` is the target, and `Pk s n ν Kh γ h` is the kernel of one step.
The chain `x` is any Markov chain with this kernel, on any probability space and with any filtration. -/
def Averages (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E)
    (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) : Prop :=
  ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One Γ (Pk s n ν Kh γ h)) ∧
    ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) →
      (∃ φ, Test N Γ φ ∧ (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧ ∫ z, φ z ∂pr.prod (stdGaussian E) = 0) ∧
      ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) →
        ∃ b, b = -∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) - ∫ z, noiseTerm s n Sh ν φ z ∂pr.prod (stdGaussian E) ∧
          Order2 Γ pr (Pk s n ν Kh γ) h₂ f b ∧
          (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
            (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
            Stat Γ (Pk s n ν Kh γ h) μ → Chain Q ℱ (Pk s n ν Kh γ h) μ x → ∀ k : ℕ, 0 < k →
            MemLp (fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
            √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
              √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) +
                2 / (k * h) * √(∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E)) + h ^ 2 * |b| +
                C * (h / √(k * h) + h / (k * h) + h ^ 3)) ∧
          ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
            [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)),
            Chain Q ℱ (Pk s n ν Kh γ h) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
            ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ k : ℕ, 0 < k →
            MemLp (fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
            √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
              √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) + h ^ 2 * |b| +
                C * B₀ * (1 / (k * h) + h / √(k * h) + h ^ 3)

/-- A nonnegative continuous function with the symmetry `Γ` and mean zero vanishes. -/
def Full (Γ : Set E) (ρ : Measure (E × E)) : Prop :=
  ∀ q : E × E → ℝ, Continuous q → (∀ z, 0 ≤ q z) → ChainDecay.Inv Γ q → Integrable q ρ → ∫ z, q z ∂ρ = 0 → ∀ z, q z = 0

end statement

section kit

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Γ : Set E} {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {γ a κ K L C : ℝ} {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ}

/-- The mini-batch chain satisfies the conditions of `Kit`, and its stationary means have the expansion of `thm:minibatch`. -/
theorem kit (T : Space Γ r m U s g W S γ a κ K L C) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    ∃ h₂, Kit (Vq a W) Γ ((m.tilted fun x => -U x).prod (stdGaussian E)) (Pk s n ν (small h₀ Kh) γ) (gen s γ) h₂ ∧
      (∀ h, 0 < h → h ≤ h₂ → One Γ (Pk s n ν (small h₀ Kh) γ h)) ∧ Prd (Vq a W) Γ s (m.tilted fun x => -U x) ∧
      ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∀ φ, Test (Vq a W) Γ φ →
        (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) →
        Order2 Γ (m.tilted fun x => -U x) (Pk s n ν (small h₀ Kh) γ) h₂ f
          (-∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) -
              ∫ z, noiseTerm s n Sh ν φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)) := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := noiseP T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  obtain ⟨h₁, θ, A, h10, h11, θ0, A0, F⟩ := law T.conf N hh (min_le_right _ _) Li hl (small_pK B) T.pV T.recur T.red
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have pp := P.prob
  obtain ⟨h₃, h30, O1, O2⟩ := everyS T B
  obtain ⟨κ₂, K₂, θ₂, h₄, κ20, -, K20, θ20, h40, h41, -, D⟩ := lyap_Pk T.conf N hh Li.l0 hl
  obtain ⟨mk, A₂, A₃, X⟩ := Pk_expands Q T.conf.γ0 (min_le_right _ _) N
  have V0 := Vq_nonneg T.conf
  have hρ : Ref (Vq a W) Γ s γ ((m.tilted fun x => -U x).prod (stdGaussian E)) :=
    ⟨inferInstance, P.int, fun φ h => int_gen Q P N h γ⟩
  refine ⟨min h₁ (min h₃ h₄), ⟨lt_min h10 (lt_min h30 h40), ((min_le_right _ _).trans (min_le_right _ _)).trans h41, V0,
    Vq_cont T.conf, T.pV, mk, fun h f mf hf => inv_P N (small_pK B) γ h mf hf,
    ⟨A₂, A₃, expands_mono X ((min_le_left _ _).trans h11)⟩, fun g hg => solve Y hρ hg,
    ⟨θ, A, θ0, A0, fun h k0 k1 => ?_⟩, ⟨θ₂, θ20, fun t t0 t1 => ?_⟩⟩, fun h k0 k1 => ?_, P, fun f hf φ t e => ?_⟩
  · have := F h k0 (k1.trans (min_le_left _ _))
    exact ⟨this.1, fun μ hμ sμ => (this.2.2 μ hμ sμ).1⟩
  · obtain ⟨c, D', c0, c1, D0, ed⟩ := exp_drift κ20 K20 t0
    refine ⟨c, D', c0, c1, D0.le, fun h k0 k1 z => ?_⟩
    have k2 := (k1.trans (min_le_right _ _)).trans (min_le_right _ _)
    exact (D h k0 k2 t t0.le t1 z).trans (ENNReal.ofReal_le_ofReal (ed h k0 (k2.trans h41) _ (V0 z)))
  · exact O1 h k0 ((k1.trans (min_le_right _ _)).trans (min_le_left _ _))
  · exact (O2 f hf φ t e).1.mono ((min_le_right _ _).trans (min_le_left _ _))

omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_test {V : E × E → ℝ} (V0 : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : Test V Γ φ) : Test V Γ fun z => ‖gv φ z‖ ^ 2 := by
  refine ⟨SC_normsq V0 (SC_gv V0 h.1), fun g hg z => ?_⟩
  simp only [gv_norm]
  exact sum_congr rfl fun i _ => by rw [show fderiv ℝ φ (z + (g, 0)) (0, stdOrthonormalBasis ℝ E i) = _ from
    (test_dir V0 h (0, stdOrthonormalBasis ℝ E i)).2 g hg z]; rfl

/-- **The theorem** for a target as in `MinibatchInstances.Good`. -/
theorem averages {N : E × E → ℝ} (G : Good N Γ r m U s γ) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (full : Full Γ ((m.tilted fun x => -U x).prod (stdGaussian E))) :
    Averages.{w} N Γ (m.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨g, W, S, a, κ, K, L, C, c, T, hc, q1, q2⟩ := G
  obtain ⟨h₂, X, F1, P, F2⟩ := kit T B
  have pp := P.prob
  have γ0 := T.conf.γ0
  have V0 := Vq_nonneg T.conf
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  have Qd := quad_of_sys Y
  have e : ∀ h, 0 < h → h ≤ min h₂ h₀ → Pk s n ν (small h₀ Kh) γ h = Pk s n ν Kh γ h := fun h k1 k2 => by
    have : kF s n (small h₀ Kh) h = kF s n Kh h := by unfold kF; rw [small_eq k1 (k2.trans (min_le_right _ _))]
    unfold Pk kK; rw [this]
  refine ⟨min h₂ h₀, lt_min X.h0 B.h0, fun h k1 k2 => ?_, fun f hf => ⟨?_, fun φ t q => ?_⟩⟩
  · have := F1 h k1 (k2.trans (min_le_left _ _))
    rwa [e h k1 k2] at this
  · -- a solution of mean zero
    have ef : ∫ z : E × E, f z.1 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂m.tilted fun x => -U x :=
      mean_fst P f
    obtain ⟨φ, t, q⟩ := X.solv _ (test_swap hc q2 hf)
    refine ⟨fun z => φ z + -(∫ y, φ y ∂(m.tilted fun x => -U x).prod (stdGaussian E)), test_swap hc q1
      ⟨t.1.add (SC.const V0 _), fun g hg z => by simp only [t.2 g hg z]⟩, fun z => ?_, ?_⟩
    · have dd : ∀ (c' : E × E) (k : ℝ), CurveTaylor.dir c' (fun z => φ z + k) = CurveTaylor.dir c' φ := fun c' k =>
        funext fun z => by simp only [CurveTaylor.dir, fderiv_add_const]
      rw [← ef, ← q z]
      simp only [gen_split V0 (t.1.add (SC.const V0 _)), gen_split V0 t.1, gO, lap, along, dd, fderiv_add_const]
    · rw [integral_add (P.int φ t.1) (integrable_const _), integral_const, probReal_univ, one_smul, add_neg_cancel]
  have t' := test_swap hc q2 t
  have hf' := test_swap hc q2 hf
  have O := F2 f hf' φ t' q
  obtain ⟨b, hb⟩ : ∃ b, b = -∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) -
    ∫ z, noiseTerm s n Sh ν φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) := ⟨_, rfl⟩
  rw [← hb] at O
  obtain ⟨D, D0, hD⟩ := O
  have O' : Order2 Γ (m.tilted fun x => -U x) (Pk s n ν Kh γ) (min h₂ h₀) f b :=
    ⟨D, D0, fun h k1 k2 => by have := hD h k1 (k2.trans (min_le_left _ _)); rwa [e h k1 k2] at this⟩
  refine ⟨b, hb, O', ?_⟩
  -- the ingredients of the abstract theorem
  have tG := grad_test V0 t'
  have eG : ∀ z, gen s γ (fun y => φ y ^ 2) z - 2 * φ z * gen s γ φ z = 2 * γ * ‖gv φ z‖ ^ 2 := fun z => by
    rw [gen_sq Qd t'.1 s γ z, gv_norm]; simp only [CurveTaylor.dir]; ring
  have hb2 : ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Pk s n ν (small h₀ Kh) γ h) μ →
      |∫ z, gen s γ φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3 := fun h k1 k2 μ hμ sμ => by
    obtain ⟨i, j⟩ := hD h k1 k2 μ hμ sμ
    simp only [q]
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul, sub_sub]
    exact j
  have d1 : ∫ z, ‖gv φ z‖ ^ 2 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = 0 → ∀ z, gen s γ φ z = 0 := fun h0 z => by
    have := degenerate (s := s) (γ := γ) V0 t'.1 (full _ tG.1.1.continuous (fun z => sq_nonneg _) tG.2 (P.int _ tG.1) h0) z.1
    rw [q] at this ⊢
    exact this
  have tq : Test (Vq a W) Γ fun z => φ z ^ 2 := test_sq V0 t'
  have d2 : ∫ z, φ z ^ 2 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = 0 →
      ∫ z, ‖gv φ z‖ ^ 2 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = 0 := fun h0 => by
    have z0 := full _ tq.1.1.continuous (fun z => sq_nonneg _) tq.2 (P.int _ tq.1) h0
    have z1 : ∀ z, ‖gv φ z‖ ^ 2 = 0 := fun z => by
      rw [gv_norm]
      exact sum_eq_zero fun i _ => by
        have : fderiv ℝ φ z (0, stdOrthonormalBasis ℝ E i) = 0 := dir_zero (fun y => by simpa using z0 y) z
        rw [this]; norm_num
    simp only [z1, integral_zero]
  -- the average of `gen φ` is the centred average of `f`
  have av : ∀ {Ω : Type w} (x : ℕ → Ω → E × E) (k : ℕ), 0 < k → (fun o => (∑ i ∈ range k, gen s γ φ (x (i + 1) o)) / k) =
      fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂(m.tilted fun x => -U x) := fun {Ω} x k hk => by
    funext o
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [q]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ k0]
  refine ⟨?_, fun θ θ0 => ?_⟩
  · obtain ⟨C, C0, H⟩ := X.stationary (b := b) (D := D) γ0 t' tG (fun z => sq_nonneg _) eG hb2 d1 d2
    refine ⟨C, C0, fun h k1 k2 {Ω m0} Q _ ℱ x μ hμ sμ hC k hk => ?_⟩
    rw [← e h k1 k2] at sμ hC
    have := H h k1 (k2.trans (min_le_left _ _)) Q ℱ x μ hμ sμ hC k hk
    rw [av x k hk] at this
    exact this
  · have θc : 0 < θ / c := by positivity
    obtain ⟨C, C0, H⟩ := X.anystart (b := b) (D := D) γ0 t' tG (fun z => sq_nonneg _) eG hb2 d1 θc
    refine ⟨C * exp θ, by positivity, fun h k1 k2 {Ω m0} Q _ ℱ x p₀ hC B₀ B1 hB k hk => ?_⟩
    rw [← e h k1 k2] at hC
    have e1 : 1 ≤ exp θ := one_le_exp θ0.le
    have st : ∫⁻ z, ENNReal.ofReal (exp (θ / c * Vq a W z)) ∂p₀ ≤ ENNReal.ofReal (exp θ * B₀) := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      refine le_trans ?_ (mul_le_mul_right hB _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      calc θ / c * Vq a W z ≤ θ / c * (c * (1 + N z)) := mul_le_mul_of_nonneg_left (q1 z) θc.le
        _ = θ + θ * N z := by field_simp
    have := H h k1 (k2.trans (min_le_left _ _)) Q ℱ x p₀ hC (exp θ * B₀) (by nlinarith) st k hk
    rw [av x k hk] at this
    refine ⟨this.1, this.2.trans (le_of_eq (by ring))⟩

end kit

section instances

variable {U : E → ℝ} {s : E → E} {γ : ℝ} {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E}
  {M : ℕ → ℝ} {h₀ R : ℝ} {S : ℕ → ℝ}

theorem open_gauss : IsOpenPosMeasure (stdGaussian E) := ⟨fun _ hU hne => (TextDirFar.open_pos hU hne).ne'⟩

/-- A target with a positive density on the whole space. -/
theorem full_space {Γ : Set E} (iU : Integrable fun x => exp (-U x)) :
    Full Γ ((volume.tilted fun x => -U x).prod (stdGaussian E)) := fun q cq q0 _ iq h0 z => by
  have o1 : IsOpenPosMeasure (volume.tilted fun x => -U x) := (absolutelyContinuous_tilted iU).isOpenPosMeasure
  have o2 : IsOpenPosMeasure (stdGaussian E) := open_gauss
  have ae := (integral_eq_zero_iff_of_nonneg q0 iq).mp h0
  exact congrFun (Measure.eq_of_ae_eq ae cq continuous_const) z

/-- **The theorem on the whole space.** -/
theorem space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) {α ζ : ℝ}
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R) :
    Averages.{w} (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  have iU : Integrable fun x => exp (-(U x + c)) := by
    obtain ⟨g', W, S, a, κ, K, L, C, c, T, -, -, -⟩ := G
    exact T.iU
  have := averages.{w} G B (full_space iU)
  rwa [tilt_const] at this

end instances

end RTS.TavgSpace
