import RTS.Optimality.PositionCovariance.PositionCovEnergyChain
import RTS.Optimality.PositionCovariance.FrictionMatricesEnergy
import RTS.Optimality.StrongBatchNoise.StrongNoiseAverages
import RTS.Optimality.FrictionMatrix.FrictionMatrixDefs

/-!
# Averages of the chain when the covariance of the batch noise depends on the position (paper: `thm:strong-general`)

The step is `h = e ^ 2`, the batch noise of the score is `(c / e) n_b`, and `A x` is the covariance of `n_b` at `x`. The limit has the friction
matrix `G = γ_r + (c² / 2) A` (`CovaStep.frc`). `kit` puts the chain into the form of `StrnMean.Kit` with the generator `genM s G`, and
`strong_of` is the theorem for a target of `thm:minibatch` with a dissipation inequality and a Poisson equation for `G`. `strong` is its case on the
whole space, for a uniformly positive `G` with the Poisson equation `FricDefs.Solv` as a hypothesis. `strong_iso` is the case of a covariance
`A x = q I`, also on a torus, where the friction is `γ_r + c² q / 2` and no Poisson equation has to be assumed.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaKit

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances ExplGrad TavgChain TavgSpace GrowWeight StrnCut StrnExpand StrnMean DuoMatrix CovaStep
open StrnSpace (Order grow_swap)
open StrnStep (T3_symm Sk_markov)
open CutSharp (BatchP small small_eq small_pK noiseP)
open ReversibleChain (Chain)
open FricDefs (Solv)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section statement

variable {β : Type*} [Fintype β] [MeasurableSpace β]

/-- **The statement of the theorem** for a friction matrix `G`. `N` measures growth, `pr` is the target, and `Sk s n ν Kh c γr e` is the
kernel of one step of size `e ^ 2` with the batch noise `(c / e) n_b` and the refresh friction `γr`. -/
def StrongM (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (ν : Measure β)
    (Kh : ℝ → β → E → E →L[ℝ] E) (c γr : ℝ) (G : E → E →L[ℝ] E) (j : ℕ) : Prop :=
  ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∀ (p : ℕ) (A : ℝ), (∀ z : E × E, |f z.1| ≤ A * (1 + N z) ^ p) →
    (∃ φ, Test N Γ φ ∧ ∀ z, genM s G φ z = f z.1 - ∫ x, f x ∂pr) ∧
    ∀ φ, Test N Γ φ → (∀ z, genM s G φ z = f z.1 - ∫ x, f x ∂pr) → ∀ θ, 0 < θ → ∃ e₂, 0 < e₂ ∧ e₂ ≤ 1 ∧ ∃ C, 0 ≤ C ∧
      ∀ e, 0 < e → e ≤ e₂ →
      (∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Sk s n ν Kh c γr e) μ →
        Integrable (fun z => f z.1) μ ∧ |∫ z, f z.1 ∂μ - ∫ x, f x ∂pr| ≤ C * e ^ j) ∧
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (Sk s n ν Kh c γr e) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
        ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
          √(2 * (∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E)) / (k * e ^ 2)) +
            C * B₀ * (1 / (k * e ^ 2) + e ^ j)

end statement

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Γ : Set E} {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {γ γr c a κ K κ₁ K₁ L C Am : ℝ} {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ} {j : ℕ}
  {A : E → E →L[ℝ] E}

/-- **The chain satisfies the conditions of `Kit`** with the generator of the friction matrix `frc γr c A`. The target satisfies `Space` with
some scalar friction `γ`, and `hd` is the dissipation inequality for the friction matrix at every point `y`. -/
theorem kit (T : Space Γ r m U s g W S γ a κ K L C) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (hA : ∀ x, ‖A x‖ ≤ Am) (κ0 : 0 < κ₁) (K0 : 0 ≤ K₁)
    (hd : ∀ (y : E) (z : E × E), 2 * ⟪z.2 + a • z.1, s z.1 - frc γr c A y z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤ -κ₁ * Vq a W z + K₁)
    (hS : ∀ f, Test (Vq a W) Γ f → ∃ ψ, Test (Vq a W) Γ ψ ∧
      ∀ z, genM s (frc γr c A) ψ z = f z - ∫ y, f y ∂(m.tilted fun x => -U x).prod (stdGaussian E))
    (g1 : 0 ≤ γr) (c0 : 0 < c) (hj : Order n Sh ν j) :
    ∃ e₀, c * e₀ ≤ h₀ ∧ Prd (Vq a W) Γ s (m.tilted fun x => -U x) ∧
      Expands (Vq a W) Γ e₀ (Sk s n ν (small h₀ Kh) c γr) (fun _ _ => 0) (genM s (frc γr c A)) (T3 s n Sh ν c) ∧
      Kit (Vq a W) Γ ((m.tilted fun x => -U x).prod (stdGaussian E)) (Sk s n ν (small h₀ Kh) c γr) (genM s (frc γr c A)) e₀ j := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := noiseP T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have V0 := Vq_nonneg T.conf
  obtain ⟨e₀, he₀⟩ : ∃ e, e = min 1 (min h₀ 1 / c) := ⟨_, rfl⟩
  have e00 : 0 < e₀ := by rw [he₀]; positivity
  have e01 : e₀ ≤ 1 := by rw [he₀]; exact min_le_left _ _
  have ce : c * e₀ ≤ min h₀ 1 := by
    have : e₀ ≤ min h₀ 1 / c := by rw [he₀]; exact min_le_right _ _
    have := (le_div_iff₀ c0).mp this; linarith
  have X := CovaStep.Sk_expands (Γ := Γ) Q N cv g1 c0 e01 ce
  refine ⟨e₀, ce.trans (min_le_left _ _), P, X, ⟨e00, e01, ?_, V0, Vq_cont T.conf, T.pV, Sk_markov N c γr, X.tame, X.test₂,
    fun φ hφ θ θ0 => ?_, hS, CovaKick.Sk_drift T.conf N hh cv hA κ0 K0 hd Li.l0 hl g1 c0⟩⟩
  · rcases hj with rfl | ⟨rfl, -⟩ <;> norm_num
  · obtain ⟨D, D0, hD⟩ := X.rem φ hφ θ θ0
    rcases hj with rfl | ⟨rfl, h3, h2⟩
    · obtain ⟨A₃, A30, hA₃⟩ := (X.test₃ φ hφ).1.slow' θ θ0
      refine ⟨D + A₃, by positivity, fun e e0 he z => ?_⟩
      have a1 := hD e e0 he z
      have a2 := hA₃ z
      obtain ⟨x, hx⟩ : ∃ x, x = exp (θ * Vq a W z) := ⟨_, rfl⟩
      have x0 : 0 < x := by rw [hx]; exact exp_pos _
      rw [← hx] at a1 a2 ⊢
      beta_reduce at a1
      have e1 := he.trans e01
      have t : act (Sk s n ν (small h₀ Kh) c γr e) φ z - (φ z + e ^ 2 * genM s (frc γr c A) φ z) =
          (act (Sk s n ν (small h₀ Kh) c γr e) φ z - (φ z + e * 0 + e ^ 2 * genM s (frc γr c A) φ z +
            e ^ 3 * T3 s n Sh ν c φ z)) + e ^ 3 * T3 s n Sh ν c φ z := by ring
      rw [t]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 3)]
      have pw : e ^ 4 ≤ e ^ 3 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
      calc _ ≤ D * e ^ 3 * x + e ^ 3 * (A₃ * x) := by gcongr; exact a1.trans (by gcongr)
        _ = _ := by ring
    · refine ⟨D, D0, fun e e0 he z => ?_⟩
      have a1 := hD e e0 he z
      beta_reduce at a1
      rw [T3_symm V0 N hφ.1 z (h3 z.1) (h2 z.1)] at a1
      have t : φ z + e * 0 + e ^ 2 * genM s (frc γr c A) φ z + e ^ 3 * 0 =
        φ z + e ^ 2 * genM s (frc γr c A) φ z := by ring
      rw [t] at a1
      exact a1

/-- A bound for the friction matrix. -/
theorem frc_le (g1 : 0 ≤ γr) (hA : ∀ x, ‖A x‖ ≤ Am) (x : E) : ‖frc γr c A x‖ ≤ γr + c ^ 2 / 2 * Am := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg g1]
    exact mul_le_of_le_one_right g1 ContinuousLinearMap.norm_id_le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr; exact hA x

variable {α ζ g₀ : ℝ}

/-- **The energy on the whole space**, for a friction matrix `frc γr c A` with the lower bound `g₀ > 0`. -/
theorem whole (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hA : ∀ x, ‖A x‖ ≤ Am) (g0 : 0 < g₀)
    (lo : ∀ x b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, frc γr c A x b⟫) (g1 : 0 ≤ γr) :
    ∃ (u : ℝ) (g : E → E) (W : E → ℝ) (a κ K L C d : ℝ), Space ({0} : Set E) id volume (fun x => U x + u) s g W S g₀ a κ K L C ∧
      0 < d ∧ (∀ z : E × E, Vq a W z ≤ d * (1 + ‖z‖ ^ 2)) ∧ (∀ z : E × E, ‖z‖ ^ 2 ≤ d * (1 + Vq a W z)) ∧
      ∀ (y : E) (z : E × E), 2 * ⟪z.2 + a • z.1, s z.1 - frc γr c A y z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤ -κ * Vq a W z + K := by
  have Am0 : 0 ≤ Am := (norm_nonneg _).trans (hA 0)
  have p : 0 ≤ c ^ 2 / 2 * Am := by positivity
  obtain ⟨u, g, W, a, κ, K, L, C, d, T, d0, q1, q2, H⟩ := CovaEnergy.energy hU gr hs α0 inw g0 (Gm := g₀ + (γr + c ^ 2 / 2 * Am))
    (by linarith)
  exact ⟨u, g, W, a, κ, K, L, C, d, T, d0, q1, q2, fun y z => H _ (lo y) ((frc_le g1 hA y).trans (by linarith)) z⟩

/-- The Poisson equation in the class of the energy. -/
theorem solv_swap {G : E → E →L[ℝ] E} {ρ : Measure (E × E)} {N V : E × E → ℝ} {d : ℝ}
    (hS : ∀ f, Test N Γ f → ∃ ψ, Test N Γ ψ ∧ ∀ z, genM s G ψ z = f z - ∫ y, f y ∂ρ) (d0 : 0 < d)
    (q1 : ∀ z, V z ≤ d * (1 + N z)) (q2 : ∀ z, N z ≤ d * (1 + V z)) (f : E × E → ℝ) (hf : Test V Γ f) :
    ∃ ψ, Test V Γ ψ ∧ ∀ z, genM s G ψ z = f z - ∫ y, f y ∂ρ := by
  obtain ⟨ψ, t, e⟩ := hS f (test_swap d0 q1 hf)
  exact ⟨ψ, test_swap d0 q2 t, e⟩

set_option maxHeartbeats 1000000 in
/-- **The theorem.** The covariance `A x` of the batch noise may depend on the position and on the direction. The energy of the target is equivalent
to `N`, and `ds` is the dissipation inequality for the friction matrix `frc γr c A`. -/
theorem strong_of {N : E × E → ℝ} (N0 : ∀ z, 0 ≤ N z) (T : Space Γ r m U s g W S γ a κ K L C) {d : ℝ} (hd : 0 < d)
    (q1 : ∀ z, Vq a W z ≤ d * (1 + N z)) (q2 : ∀ z, N z ≤ d * (1 + Vq a W z)) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (hA : ∀ x, ‖A x‖ ≤ Am) (κ0 : 0 < κ₁) (K0 : 0 ≤ K₁)
    (ds : ∀ (y : E) (z : E × E), 2 * ⟪z.2 + a • z.1, s z.1 - frc γr c A y z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤ -κ₁ * Vq a W z + K₁)
    (lo : ∀ x b, 0 ≤ ⟪b, frc γr c A x b⟫)
    (hS : ∀ f, Test N Γ f → ∃ ψ, Test N Γ ψ ∧
      ∀ z, genM s (frc γr c A) ψ z = f z - ∫ y, f y ∂(m.tilted fun x => -U x).prod (stdGaussian E))
    (g1 : 0 ≤ γr) (c0 : 0 < c) (hj : Order n Sh ν j) :
    StrongM.{w} N Γ (m.tilted fun x => -U x) s n ν Kh c γr (frc γr c A) j := by
  obtain ⟨e₀, ce, P, -, X⟩ := kit T B cv hA κ0 K0 ds (solv_swap hS hd q1 q2) g1 c0 hj
  have pp := P.prob
  have V0 := Vq_nonneg T.conf
  obtain ⟨G, hG⟩ : ∃ G, G = frc γr c A := ⟨_, rfl⟩
  rw [← hG] at X lo ⊢
  have es : ∀ e, 0 < e → e ≤ e₀ → Sk s n ν (small h₀ Kh) c γr e = Sk s n ν Kh c γr e := fun e k1 k2 => by
    unfold Sk; rw [small_eq (by positivity) ((by gcongr : c * e ≤ c * e₀).trans ce)]
  intro f hf p D hp
  have ef : ∫ z : E × E, f z.1 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂m.tilted fun x => -U x :=
    mean_fst P f
  refine ⟨?_, fun φ t e θ θ0 => ?_⟩
  · obtain ⟨φ, t, q⟩ := X.solv _ (test_swap hd q2 hf)
    exact ⟨φ, test_swap hd q1 t, fun z => by rw [q, ef]⟩
  have t' := test_swap hd q2 t
  have tq : Test (Vq a W) Γ fun z => φ z ^ 2 := test_sq V0 t'
  have eG : ∀ z, genM s G (fun y => φ y ^ 2) z - 2 * φ z * genM s G φ z = 2 * ⟪gv φ z, G z.1 (gv φ z)⟫ := fun z =>
    genM_sq V0 t'.1 s G z
  have tΘ : Test (Vq a W) Γ fun z => 2 * ⟪gv φ z, G z.1 (gv φ z)⟫ := by
    have a1 := X.tG _ tq
    have a2 := X.tG _ t'
    refine ⟨?_, fun g hg z => by simp only [← eG, a1.2 g hg, a2.2 g hg, t'.2 g hg]⟩
    have := a1.1.add ((SC_mul V0 t'.1 a2.1).smul (-2))
    convert this using 1
    funext z
    rw [← eG]; simp only [smul_eq_mul]; ring
  obtain ⟨F0, gr'⟩ := grow_swap (f := fun z : E × E => f z.1) N0 V0 hd q2 hp (∫ x, f x ∂m.tilted fun x => -U x)
  have I0 : 0 ≤ ∫ z, 2 * ⟪gv φ z, G z.1 (gv φ z)⟫ ∂(m.tilted fun x => -U x).prod (stdGaussian E) :=
    integral_nonneg fun z => by
      have := lo z.1 (gv φ z)
      positivity
  obtain ⟨θ₁, θ₁0, H⟩ := Kit.main.{w} X t' tq tΘ eG I0 F0 fun z => by rw [e]; exact gr' z
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = min θ₁ (θ / d) := ⟨_, rfl⟩
  have θ'0 : 0 < θ' := by rw [hθ']; positivity
  have θd : θ' * d ≤ θ := by
    have : θ' ≤ θ / d := by rw [hθ']; exact min_le_right _ _
    exact (le_div_iff₀ hd).mp this
  obtain ⟨e₂, e20, e21, D', D0, J⟩ := H θ' θ'0 (by rw [hθ']; exact min_le_left _ _)
  refine ⟨e₂, e20, e21.trans X.e1, D' * exp θ, by positivity, fun t t0 h2 => ?_⟩
  have o1 : 1 ≤ exp θ := one_le_exp θ0.le
  obtain ⟨J1, J2⟩ := J t t0 h2
  rw [es t t0 (h2.trans e21)] at J1 J2
  constructor
  · intro μ hμ sμ
    obtain ⟨-, i, b⟩ := J1 μ hμ sμ
    simp only [e] at b
    have i' : Integrable (fun z : E × E => f z.1) μ := by
      have := i.add (integrable_const (∫ x, f x ∂m.tilted fun x => -U x))
      exact this.congr (.of_forall fun z => by change genM s G φ z + _ = f z.1; rw [e]; ring)
    rw [integral_sub i' (integrable_const _), integral_const, probReal_univ, one_smul] at b
    exact ⟨i', b.trans (by gcongr; exact le_mul_of_one_le_right D0 o1)⟩
  · intro Ω m0 Q _ ℱ x p₀ hc B₀ B1 hB k hk
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have av : (fun o => (∑ i ∈ range k, genM s G φ (x (i + 1) o)) / k) =
        fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂(m.tilted fun x => -U x) := by
      funext o
      simp only [e]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ k0]
    have st : ∫⁻ z, ENNReal.ofReal (wt θ' (t ^ 2) (Vq a W z)) ∂p₀ ≤ ENNReal.ofReal (exp θ * B₀) := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      refine le_trans ?_ (mul_le_mul_right hB _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal ((wt_le_exp (by positivity) θ'0.le (V0 z)).trans (exp_le_exp.mpr ?_))
      calc θ' * Vq a W z ≤ θ' * (d * (1 + N z)) := mul_le_mul_of_nonneg_left (q1 z) θ'0.le
        _ = θ' * d * (1 + N z) := by ring
        _ ≤ θ * (1 + N z) := mul_le_mul_of_nonneg_right θd (by linarith [N0 z])
        _ = _ := by ring
    have := J2 Q ℱ x p₀ hc (exp θ * B₀) (by nlinarith) st k hk
    rw [av, integral_const_mul] at this
    exact ⟨this.1, this.2.trans (le_of_eq (by ring))⟩

/-- **The theorem on the whole space** for a uniformly positive friction matrix. -/
theorem strong (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (hA : ∀ x, ‖A x‖ ≤ Am) (g0 : 0 < g₀)
    (lo : ∀ x b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, frc γr c A x b⟫) (hS : Solv s (frc γr c A) (volume.tilted fun x => -U x))
    (g1 : 0 ≤ γr) (c0 : 0 < c) (hj : Order n Sh ν j) :
    StrongM.{w} (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s n ν Kh c γr (frc γr c A) j := by
  obtain ⟨u, g, W, a, κ, K, L, C, d, T, hd, q1, q2, ds⟩ := whole hU gr hs α0 inw hA g0 lo g1
  have H := strong_of.{w} (fun z => sq_nonneg ‖z‖) T hd q1 q2 B cv hA T.conf.κ0 T.conf.K0 ds
    (fun x b => le_trans (by positivity) (lo x b)) (j := j)
  simp only [tilt_const] at H
  exact H hS g1 c0 hj

/-- **The theorem for isotropic batch noise** and a target as in `MinibatchInstances.Good`, on the whole space or on a torus. -/
theorem strong_iso {N : E × E → ℝ} {q : ℝ} (N0 : ∀ z, 0 ≤ N z) (G : Good N Γ r m U s (γr + c ^ 2 * q / 2)) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (g1 : 0 ≤ γr) (c0 : 0 < c) (hj : Order n Sh ν j) :
    StrongM.{w} N Γ (m.tilted fun x => -U x) s n ν Kh c γr (fun _ => (γr + c ^ 2 * q / 2) • ContinuousLinearMap.id ℝ E) j := by
  have fe : frc γr c (fun _ => q • ContinuousLinearMap.id ℝ E) = fun _ : E => (γr + c ^ 2 * q / 2) • ContinuousLinearMap.id ℝ E := by
    funext x; rw [frc]; module
  have sol := G.solvable
  obtain ⟨g, W, S, a, κ, K, L, C, d, T, hd, q1, q2⟩ := G
  rw [← fe]
  refine strong_of.{w} N0 T hd q1 q2 B (fun x w => iso x w) (fun _ => le_rfl) T.conf.κ0 T.conf.K0 (fun y z => ?_) (fun x b => ?_)
    (fun f hf => ?_) g1 c0 hj
  · rw [fe]; exact T.conf.diss z
  · rw [fe]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_nonneg T.conf.γ0.le (sq_nonneg _)
  · obtain ⟨ψ, t, e⟩ := sol f hf
    exact ⟨ψ, t, fun z => by rw [fe, genM_one N0 t.1, e]⟩

end RTS.CovaKit
