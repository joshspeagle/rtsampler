import RTS.Optimality.StrongBatchNoise.StrongNoiseAlgorithm
import RTS.Optimality.StrongBatchNoise.StrongNoiseLeadingBias
import RTS.Optimality.StrongBatchNoise.StrongNoiseThirdOrder

/-!
# The leading term of the bias of Algorithm 2 with strong noise (paper: `thm:strong-general`)

`algo_lead`: with the errors `√(2 B γn / h) ξ i` of the scores, every stationary law has
`E f = E_π f + √h (2 γn)^(3/2) / (3 √B) E[∑ w i (ξ i · ∇_v)³ φ] + O(h)`, where `φ` solves the Poisson equation with the friction `γr + γn`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnBias

open StepLyap ChainLyap StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  BiasFormula TargetLaw TavgSpace CutSharp BatchVar GrowData StrnExpand StrnStep StrnBatch StrnAlgo StrnLead StrnThird
open StepSplitting hiding tr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {w : ι → ℝ} {ξ : ι → E → E} {s : E → E}

/-- The mean of the third-order term, for the targets of `thm:minibatch`. -/
theorem mean_T3 {N : E × E → ℝ} {Γ : Set E} {r : E → E} {m : Measure E} {U : E → ℝ} {γ γr c q : ℝ}
    {Kh : ℝ → (J → ι) × (J → ι) → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ} (G : Good N Γ r m U s γ)
    (B : BatchP Γ (nB (J := J) ξ) (SB ξ) ν Kh M h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪nB (J := J) ξ b x, w⟫ • nB ξ b x = q • w) (g1 : 0 ≤ γr) (c0 : 0 < c)
    (hξ : ∀ i, BD (ξ i)) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) {φ : E × E → ℝ} (t : Test N Γ φ) :
    ∫ z, T3 s (nB (J := J) ξ) (SB ξ) ν c φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) =
      -(c ^ 3 / (3 * (2 * Fintype.card J) ^ 2)) * ∫ z, cub w ξ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) := by
  obtain ⟨g, W, S, a, κ, K, L, C, d, T, hd, q1, q2⟩ := G
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, H, Li, hl⟩ := noiseP T B
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have t' := test_swap hd q2 t
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  have X := Sk_expands (Γ := Γ) (e₀ := min 1 (min h₀ 1 / c)) Q H iso g1 c0 (min_le_left _ _) (by
    have := (le_div_iff₀ c0).mp (min_le_right 1 (min h₀ 1 / c)); linarith)
  exact third_mean Q P H hξ w1 m0 hN hν t'.1 (X.test₃ φ t').1

/-- **The leading term of the bias of the algorithm.** The hypotheses are those of `StrnAlgo.algo`. -/
theorem algo_lead {κ γr γn : ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w) b)
    {f : E → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ}
    (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p) {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s (γr + γn) φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) :
    ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ →
      |∫ z, f z.1 ∂μ - ∫ x, f x ∂(volume.tilted fun x => -U x) - √h * (2 * γn * √(2 * γn) / (3 * √(2 * Fintype.card J)) *
        ∫ z, cub w ξ φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E))| ≤ C * h := by
  obtain ⟨M, h₀, R, B, ib⟩ := StrnAlgo.batch (J := J) κ0 hN w0 w1 hξ m0 iso hν
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c2 : c ^ 2 * (1 / (2 * Fintype.card J)) / 2 = γn := by rw [hc, sq_sqrt (by positivity)]; field_simp
  have c3 : c ^ 3 / (3 * (2 * Fintype.card J) ^ 2) = 2 * γn * √(2 * γn) / (3 * √(2 * Fintype.card J)) := by
    obtain ⟨b, hb⟩ : ∃ b, b = √(2 * (Fintype.card J : ℝ)) := ⟨_, rfl⟩
    have b0 : 0 < b := by rw [hb]; positivity
    have b2 : b ^ 2 = 2 * Fintype.card J := by rw [hb]; exact sq_sqrt (by positivity)
    have cb : c = b * √(2 * γn) := by rw [hc, hb, ← sqrt_mul (by positivity)]; congr 1; ring
    have g3 : √(2 * γn) ^ 2 = 2 * γn := sq_sqrt (by positivity)
    rw [← hb, ← b2, cb, show (b * √(2 * γn)) ^ 3 = b ^ 3 * (√(2 * γn) ^ 2 * √(2 * γn)) by ring, g3]
    field_simp
  obtain ⟨d, G⟩ := good_space (γ := γr + c ^ 2 * (1 / (2 * Fintype.card J)) / 2) (by rw [c2]; positivity) hU gr hs α0 inw
  have A0 : 0 ≤ A := by have := (abs_nonneg _).trans (hA 0); simpa using this
  obtain ⟨h₃, h30, -, C₃, C30, H₃⟩ :=
    (StrnAlgo.algo.{0} (j := 1) g1 g2 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 iso hν (.inl rfl) f hf p A hA).2 φ t e 1 one_pos
  obtain ⟨e₂, e20, D, D0, H⟩ := lead (fun z => by positivity) G B ib (by positivity) g1 c0 (f := f) (p := p) (A := A)
    (fun z => (hA z.1).trans (by gcongr; exact norm_fst_le z)) t
    (fun z => by rw [c2, tilt_const]; exact e z)
  rw [mean_T3 G B ib g1 c0 hξ w1 m0 hN hν t, tilt_const, c3] at H
  refine ⟨min h₃ (e₂ ^ 2), by positivity, D, D0, fun h k0 k1 μ hμ sμ => ?_⟩
  have s0 : 0 < √h := sqrt_pos.mpr k0
  have s1 : √h ≤ e₂ := by rw [← sqrt_sq e20.le]; exact sqrt_le_sqrt (k1.trans (min_le_right _ _))
  have q : √h ^ 2 = h := sq_sqrt k0.le
  have ek : Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h = Sk s (nB ξ) ν (KB κ fun _ => ξ) c γr √h := by
    rw [loud_eq g2, ← hc, Pk_big k0]
  have i := ((H₃ h k0 (k1.trans (min_le_left _ _))).1 μ hμ sμ).1
  have := H √h s0 s1 μ hμ (ek ▸ sμ) i
  rw [q] at this
  refine (le_of_eq ?_).trans this
  congr 1; ring

end RTS.StrnBias
