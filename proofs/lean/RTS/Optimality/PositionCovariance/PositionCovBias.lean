import RTS.Optimality.PositionCovariance.PositionCovAlgorithm
import RTS.Optimality.StrongBatchNoise.StrongNoiseLeadingBias
import RTS.Optimality.StrongBatchNoise.StrongNoiseThirdOrder

/-!
# The leading term of the bias when the covariance of the errors depends on the position (paper: `thm:strong-general`)

`algo_lead`: with the errors `√(2 B γn / h) ξ i` of the scores, every stationary law has
`E f = E_π f + √h (2 γn)^(3/2) / (3 √B) E[∑ w i (ξ i · ∇_v)³ φ] + O(h)`, where `φ` solves the Poisson equation with the friction matrix
`γr + γn Σ(x)`. `lead_of` inserts the third-order term `StrnExpand.T3` of one step into the first-order formula `StrnLead.mean_lead`, for every
batch on the whole space or a torus. `lead` adds the mean of this term, `StrnThird.third_mean`, for the batches of the algorithm.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaBias

open StepLyap ChainLyap StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  BiasFormula TargetLaw TavgSpace CutSharp BatchVar GrowData StrnExpand StrnStep StrnBatch StrnAlgo StrnLead StrnThird DuoMatrix
  CovaStep CovaKit CovaAlgo
open StepSplitting hiding tr
open StrnSpace (grow_swap)
open FricDefs (Solv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {U : E → ℝ} {S : ℕ → ℝ} {α ζ g₀ γr c Am : ℝ} {A : E → E →L[ℝ] E}

section space

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Γ : Set E} {N : E × E → ℝ} {r : E → E} {m : Measure E}
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ}

/-- **The leading term of the bias of the chain** with the step `e ^ 2` and the batch noise `(c / e) n_b`, on the whole space or a torus. The
covariance `A x` of `n_b` may depend on the position, and the hypotheses are those of `CovaKit.strong_of`. -/
theorem lead_of (N0 : ∀ z, 0 ≤ N z) {g : E → E} {W : E → ℝ} {γ a κ K L C : ℝ} (T : Space Γ r m U s g W S γ a κ K L C) {d : ℝ} (hd : 0 < d)
    (q1 : ∀ z, Vq a W z ≤ d * (1 + N z)) (q2 : ∀ z, N z ≤ d * (1 + Vq a W z)) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (hA : ∀ x, ‖A x‖ ≤ Am) {κ₁ K₁ : ℝ} (κ0 : 0 < κ₁) (K0 : 0 ≤ K₁)
    (ds : ∀ (y : E) (z : E × E), 2 * ⟪z.2 + a • z.1, s z.1 - frc γr c A y z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤ -κ₁ * Vq a W z + K₁)
    (hS : ∀ f, Test N Γ f → ∃ ψ, Test N Γ ψ ∧
      ∀ z, genM s (frc γr c A) ψ z = f z - ∫ y, f y ∂(m.tilted fun x => -U x).prod (stdGaussian E))
    (g1 : 0 ≤ γr) (c0 : 0 < c) {f : E → ℝ} {p : ℕ} {D : ℝ} (hp : ∀ z : E × E, |f z.1| ≤ D * (1 + N z) ^ p) {φ : E × E → ℝ} (t : Test N Γ φ)
    (e : ∀ z, genM s (frc γr c A) φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) :
    ∃ e₂, 0 < e₂ ∧ ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat Γ (Sk s n ν Kh c γr e) μ → Integrable (fun z => f z.1) μ →
      |∫ z, f z.1 ∂μ - ∫ x, f x ∂(m.tilted fun x => -U x) +
        e * ∫ z, T3 s n Sh ν c φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)| ≤ C * e ^ 2 := by
  obtain ⟨e₀, ce, P, Z, X⟩ := kit T B cv hA κ0 K0 ds (solv_swap hS hd q1 q2) g1 c0 (.inl rfl)
  have t' := test_swap hd q2 t
  obtain ⟨F0, gr'⟩ := grow_swap (f := fun z : E × E => f z.1) N0 X.V0 hd q2 hp (∫ x, f x ∂m.tilted fun x => -U x)
  obtain ⟨e₂, e20, e21, D, D0, H⟩ := mean_lead X le_rfl t' (Z.test₃ φ t') (fun θ θ0 => by
    obtain ⟨A', A0, hA'⟩ := Z.rem φ t' θ θ0
    refine ⟨A', A0, fun e e0 he z => ?_⟩
    have := hA' e e0 he z
    beta_reduce at this
    have x : φ z + e * 0 + e ^ 2 * genM s (frc γr c A) φ z + e ^ 3 * T3 s n Sh ν c φ z =
      φ z + e ^ 2 * (genM s (frc γr c A) φ z + e * T3 s n Sh ν c φ z) := by ring
    rwa [x] at this) F0 fun z => by rw [e]; exact gr' z
  refine ⟨e₂, e20, D, D0, fun t t0 h2 μ hμ sμ i => ?_⟩
  have es : Sk s n ν (small h₀ Kh) c γr t = Sk s n ν Kh c γr t := by
    unfold Sk; rw [small_eq (by positivity) ((by gcongr; exact h2.trans e21 : c * t ≤ c * e₀).trans ce)]
  have := H t t0 h2 μ hμ (es ▸ sμ)
  simp only [e] at this
  rwa [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul] at this

/-- The same for errors with the covariance `q I`, where the friction is the number `γr + c² q / 2`. -/
theorem lead_iso {q : ℝ} (N0 : ∀ z, 0 ≤ N z) (G : Good N Γ r m U s (γr + c ^ 2 * q / 2)) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (g1 : 0 ≤ γr) (c0 : 0 < c) {f : E → ℝ} {p : ℕ} {D : ℝ}
    (hp : ∀ z : E × E, |f z.1| ≤ D * (1 + N z) ^ p) {φ : E × E → ℝ} (t : Test N Γ φ)
    (e : ∀ z, gen s (γr + c ^ 2 * q / 2) φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) :
    ∃ e₂, 0 < e₂ ∧ ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat Γ (Sk s n ν Kh c γr e) μ → Integrable (fun z => f z.1) μ →
      |∫ z, f z.1 ∂μ - ∫ x, f x ∂(m.tilted fun x => -U x) +
        e * ∫ z, T3 s n Sh ν c φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)| ≤ C * e ^ 2 := by
  have fe : frc γr c (fun _ => q • ContinuousLinearMap.id ℝ E) = fun _ : E => (γr + c ^ 2 * q / 2) • ContinuousLinearMap.id ℝ E := by
    funext x; rw [frc]; module
  have sol := G.solvable
  obtain ⟨g, W, S, a, κ, K, L, C, d, T, hd, q1, q2⟩ := G
  refine lead_of N0 T hd q1 q2 B (fun x w => iso x w) (fun _ => le_rfl) T.conf.κ0 T.conf.K0 (fun y z => by rw [fe]; exact T.conf.diss z)
    (fun f hf => ?_) g1 c0 hp t fun z => by rw [fe, genM_one N0 t.1, e]
  obtain ⟨ψ, t, e⟩ := sol f hf
  exact ⟨ψ, t, fun z => by rw [fe, genM_one N0 t.1, e]⟩

end space

/-- **The leading term of the bias of the chain** with the step `e ^ 2` and the batch noise `(c / e) n_b`. The covariance `A x` of `n_b` may
depend on the position. -/
theorem lead {Kh : ℝ → (J → ι) × (J → ι) → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ} (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ)
    (B : BatchP ({0} : Set E) (nB (J := J) ξ) (SB ξ) ν Kh M h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪nB (J := J) ξ b x, w⟫ • nB ξ b x = A x w) (hA : ∀ x, ‖A x‖ ≤ Am) (g0 : 0 < g₀)
    (lo : ∀ x b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, frc γr c A x b⟫) (hS : Solv s (frc γr c A) (volume.tilted fun x => -U x)) (g1 : 0 ≤ γr) (c0 : 0 < c)
    (hξ : ∀ i, BD (ξ i)) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) {f : E → ℝ} {p : ℕ} {D : ℝ} (hp : ∀ z : E × E, |f z.1| ≤ D * (1 + ‖z‖ ^ 2) ^ p)
    {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, genM s (frc γr c A) φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) :
    ∃ e₂, 0 < e₂ ∧ ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat {0} (Sk s (nB (J := J) ξ) ν Kh c γr e) μ → Integrable (fun z => f z.1) μ →
      |∫ z, f z.1 ∂μ - ∫ x, f x ∂(volume.tilted fun x => -U x) + e * (-(c ^ 3 / (3 * (2 * Fintype.card J) ^ 2)) *
        ∫ z, cub w ξ φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E))| ≤ C * e ^ 2 := by
  obtain ⟨u, g, W, a, κ, K, L, C, d, T, hd, q1, q2, ds⟩ := whole hU gr hs α0 inw hA g0 lo g1
  have K' := kit T B cv hA T.conf.κ0 T.conf.K0 ds (j := 1)
  have H := lead_of (fun z : E × E => sq_nonneg ‖z‖) T hd q1 q2 B cv hA T.conf.κ0 T.conf.K0 ds (f := f) (p := p) (D := D) (φ := φ)
  simp only [tilt_const] at K' H
  obtain ⟨e₀, ce, P, Z, X⟩ := K' (solv_swap hS hd q1 q2) g1 c0 (.inl rfl)
  obtain ⟨κ', K'', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, H', Li, hl⟩ := noiseP T B
  have t' := test_swap hd q2 t
  rw [← third_mean (quad_of_sys Y) P H' hξ w1 m0 hN hν t'.1 (Z.test₃ φ t').1]
  exact H hS g1 c0 hp t e

/-- **The leading term of the bias of the algorithm.** The hypotheses are those of `CovaAlgo.algo`. -/
theorem algo_lead {κ γn : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w ξ γr γn x a⟫) (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (hS : Solv s (fric w ξ γr γn) (volume.tilted fun x => -U x))
    {f : E → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {D : ℝ}
    (hD : ∀ x, |f x| ≤ D * (1 + ‖x‖ ^ 2) ^ p) {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, genM s (fric w ξ γr γn) φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) :
    ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ →
      |∫ z, f z.1 ∂μ - ∫ x, f x ∂(volume.tilted fun x => -U x) - √h * (2 * γn * √(2 * γn) / (3 * √(2 * Fintype.card J)) *
        ∫ z, cub w ξ φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E))| ≤ C * h := by
  obtain ⟨M, h₀, R, B, ib⟩ := CovaAlgo.batch (J := J) (κ := κ) κ0 hN w0 w1 hξ m0 hν
  have fe := frc_eq (J := J) (by omega) g2 w ξ γr
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  rw [← hc] at fe
  have c3 : c ^ 3 / (3 * (2 * Fintype.card J) ^ 2) = 2 * γn * √(2 * γn) / (3 * √(2 * Fintype.card J)) := by
    obtain ⟨b, hb⟩ : ∃ b, b = √(2 * (Fintype.card J : ℝ)) := ⟨_, rfl⟩
    have b0 : 0 < b := by rw [hb]; positivity
    have b2 : b ^ 2 = 2 * Fintype.card J := by rw [hb]; exact sq_sqrt (by positivity)
    have cb : c = b * √(2 * γn) := by rw [hc, hb, ← sqrt_mul (by positivity)]; congr 1; ring
    have g3 : √(2 * γn) ^ 2 = 2 * γn := sq_sqrt (by positivity)
    rw [← hb, ← b2, cb, show (b * √(2 * γn)) ^ 3 = b ^ 3 * (√(2 * γn) ^ 2 * √(2 * γn)) by ring, g3]
    field_simp
  obtain ⟨Am, hA⟩ := cov_le w hξ (1 / (2 * Fintype.card J) : ℝ)
  have D0 : 0 ≤ D := by have := (abs_nonneg _).trans (hD 0); simpa using this
  obtain ⟨h₃, h30, -, C₃, C30, H₃⟩ :=
    (CovaAlgo.algo.{0} (j := 1) g1 g2 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 g0 lo hν hS (.inl rfl) f hf p D hD).2 φ t e 1 one_pos
  obtain ⟨e₂, e20, C, C0, H⟩ := lead (w := w) hU gr hs α0 inw B ib hA g0 (by rw [fe]; exact lo) (by rw [fe]; exact hS) g1 c0 hξ w1 m0 hN hν
    (f := f) (p := p) (D := D) (fun z => (hD z.1).trans (by gcongr; exact norm_fst_le z)) t (fun z => by rw [fe]; exact e z)
  rw [c3] at H
  refine ⟨min h₃ (e₂ ^ 2), by positivity, C, C0, fun h k0 k1 μ hμ sμ => ?_⟩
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

end RTS.CovaBias
