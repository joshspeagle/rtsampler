import RTS.Optimality.StrongBatchNoise.StrongNoiseEnergyChain
import RTS.Optimality.StrongBatchNoise.StrongNoiseWeightAverages
import RTS.Accuracy.ErrorOfAverages.MiniBatchAverages

/-!
# Averages of the chain with score noise of order `h ^ (-1/2)` (paper: `thm:strong-general`)

`kit` puts a target of `thm:minibatch` and a batch with isotropic noise into the form of `StrnMean.Kit`, and `strong` is the theorem
for the chain with the kernel `StrnExpand.Sk`: the step is `h = e ^ 2` and the batch noise of the score is `(c / e) n_b`. The
friction of the limit is `γ_r + c² q / 2`, where `q I` is the covariance of `n_b`. The refresh friction `γ_r` may be zero.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnSpace

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances ExplGrad TavgChain TavgSpace GrowWeight StrnCut StrnExpand StrnStep StrnMean
open CutSharp (BatchP small small_eq small_pK noiseP)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section statement

variable {β : Type*} [Fintype β] [MeasurableSpace β]

/-- The order `j` of the error in powers of `√h`: it is one in general, and two if the third moments of the batch noise and its
correlation with the estimated covariance vanish. -/
def Order (n : β → E → E) (Sh : β → E → E →L[ℝ] E) (ν : Measure β) (j : ℕ) : Prop :=
  j = 1 ∨ j = 2 ∧ (∀ x a b d, ∑ i, ν.real {i} * (⟪n i x, a⟫ * ⟪n i x, b⟫ * ⟪n i x, d⟫) = 0) ∧
    ∀ x a b w, ∑ i, ν.real {i} * (⟪Sh i x w, a⟫ * ⟪n i x, b⟫) = 0

/-- **The statement of the theorem.** `N` measures growth, `pr` is the target, and `Sk s n ν Kh c γr e` is the kernel of one step
of size `e ^ 2` with the batch noise `(c / e) n_b` and the refresh friction `γr`. The friction of the limit is `γ`. -/
def Strong (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (ν : Measure β)
    (Kh : ℝ → β → E → E →L[ℝ] E) (c γr γ : ℝ) (j : ℕ) : Prop :=
  ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∀ (p : ℕ) (A : ℝ), (∀ z : E × E, |f z.1| ≤ A * (1 + N z) ^ p) →
    (∃ φ, Test N Γ φ ∧ ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
    ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) → ∀ θ, 0 < θ → ∃ e₂, 0 < e₂ ∧ e₂ ≤ 1 ∧ ∃ C, 0 ≤ C ∧
      ∀ e, 0 < e → e ≤ e₂ →
      (∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Sk s n ν Kh c γr e) μ →
        Integrable (fun z => f z.1) μ ∧ |∫ z, f z.1 ∂μ - ∫ x, f x ∂pr| ≤ C * e ^ j) ∧
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (Sk s n ν Kh c γr e) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
        ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
          √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * e ^ 2)) +
            C * B₀ * (1 / (k * e ^ 2) + e ^ j)

end statement

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Γ : Set E} {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {γr c q a κ K L C : ℝ} {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ} {j : ℕ}

/-- The chain with strong noise satisfies the conditions of `Kit`, and `T3` is the third-order term of its expansion. -/
theorem kit (T : Space Γ r m U s g W S (γr + c ^ 2 * q / 2) a κ K L C) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (q0 : 0 ≤ q) (g1 : 0 ≤ γr) (c0 : 0 < c) (hj : Order n Sh ν j) :
    ∃ e₀, c * e₀ ≤ h₀ ∧ Prd (Vq a W) Γ s (m.tilted fun x => -U x) ∧
      Expands (Vq a W) Γ e₀ (Sk s n ν (small h₀ Kh) c γr) (fun _ _ => 0) (gen s (γr + c ^ 2 * q / 2)) (T3 s n Sh ν c) ∧
      Kit (Vq a W) Γ ((m.tilted fun x => -U x).prod (stdGaussian E)) (Sk s n ν (small h₀ Kh) c γr)
        (gen s (γr + c ^ 2 * q / 2)) e₀ j := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := noiseP T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have pp := P.prob
  have V0 := Vq_nonneg T.conf
  have hρ : Ref (Vq a W) Γ s (γr + c ^ 2 * q / 2) ((m.tilted fun x => -U x).prod (stdGaussian E)) :=
    ⟨inferInstance, P.int, fun φ h => int_gen Q P N h _⟩
  obtain ⟨e₀, he₀⟩ : ∃ e, e = min 1 (min h₀ 1 / c) := ⟨_, rfl⟩
  have e00 : 0 < e₀ := by rw [he₀]; positivity
  have e01 : e₀ ≤ 1 := by rw [he₀]; exact min_le_left _ _
  have ce : c * e₀ ≤ min h₀ 1 := by
    have : e₀ ≤ min h₀ 1 / c := by rw [he₀]; exact min_le_right _ _
    have := (le_div_iff₀ c0).mp this; linarith
  have X := Sk_expands (Γ := Γ) Q N iso g1 c0 e01 ce
  refine ⟨e₀, ce.trans (min_le_left _ _), P, X, ⟨e00, e01, ?_, V0, Vq_cont T.conf, T.pV, Sk_markov N c γr, X.tame, X.test₂,
    fun φ hφ θ θ0 => ?_, fun g hg => solve Y hρ hg, StrnKick.Sk_drift T.conf N hh iso q0 Li.l0 hl g1 c0⟩⟩
  · rcases hj with rfl | ⟨rfl, -⟩ <;> norm_num
  · obtain ⟨A, A0, hA⟩ := X.rem φ hφ θ θ0
    rcases hj with rfl | ⟨rfl, h3, h2⟩
    · obtain ⟨A₃, A30, hA₃⟩ := (X.test₃ φ hφ).1.slow' θ θ0
      refine ⟨A + A₃, by positivity, fun e e0 he z => ?_⟩
      have a1 := hA e e0 he z
      have a2 := hA₃ z
      obtain ⟨x, hx⟩ : ∃ x, x = exp (θ * Vq a W z) := ⟨_, rfl⟩
      have x0 : 0 < x := by rw [hx]; exact exp_pos _
      rw [← hx] at a1 a2 ⊢
      beta_reduce at a1
      have e1 := he.trans e01
      have t : act (Sk s n ν (small h₀ Kh) c γr e) φ z - (φ z + e ^ 2 * gen s (γr + c ^ 2 * q / 2) φ z) =
          (act (Sk s n ν (small h₀ Kh) c γr e) φ z - (φ z + e * 0 + e ^ 2 * gen s (γr + c ^ 2 * q / 2) φ z +
            e ^ 3 * T3 s n Sh ν c φ z)) + e ^ 3 * T3 s n Sh ν c φ z := by ring
      rw [t]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 3)]
      have pw : e ^ 4 ≤ e ^ 3 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
      calc _ ≤ A * e ^ 3 * x + e ^ 3 * (A₃ * x) := by gcongr; exact a1.trans (by gcongr)
        _ = _ := by ring
    · refine ⟨A, A0, fun e e0 he z => ?_⟩
      have a1 := hA e e0 he z
      beta_reduce at a1
      rw [T3_symm V0 N hφ.1 z (h3 z.1) (h2 z.1)] at a1
      have t : φ z + e * 0 + e ^ 2 * gen s (γr + c ^ 2 * q / 2) φ z + e ^ 3 * 0 =
        φ z + e ^ 2 * gen s (γr + c ^ 2 * q / 2) φ z := by ring
      rw [t] at a1
      exact a1

/-- Polynomial growth in terms of another measure of growth. -/
theorem grow_swap {X : Type*} {N V f : X → ℝ} {d A : ℝ} {p : ℕ} [Nonempty X] (N0 : ∀ z, 0 ≤ N z) (V0 : ∀ z, 0 ≤ V z) (hd : 0 < d)
    (q2 : ∀ z, N z ≤ d * (1 + V z)) (hp : ∀ z, |f z| ≤ A * (1 + N z) ^ p) (F : ℝ) :
    0 ≤ A * (1 + d) ^ p + |F| ∧ ∀ z, |f z - F| ≤ (A * (1 + d) ^ p + |F|) * (1 + V z) ^ p := by
  have A0 : 0 ≤ A := by
    obtain ⟨z⟩ := ‹Nonempty X›
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hp z)) (pow_pos (by linarith [N0 z]) p)
  refine ⟨by positivity, fun z => ?_⟩
  have v := V0 z
  have x1 : (1 : ℝ) ≤ (1 + V z) ^ p := one_le_pow₀ (by linarith)
  have x2 : 1 + N z ≤ (1 + d) * (1 + V z) := by linarith [q2 z]
  have x3 : (1 + N z) ^ p ≤ (1 + d) ^ p * (1 + V z) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [N0 z]) x2 p
  refine (abs_sub _ _).trans ?_
  calc _ ≤ A * ((1 + d) ^ p * (1 + V z) ^ p) + |F| * (1 + V z) ^ p :=
        add_le_add ((hp z).trans (by gcongr)) (le_mul_of_one_le_right (abs_nonneg _) x1)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The theorem** for a target as in `MinibatchInstances.Good` and isotropic batch noise. -/
theorem strong {N : E × E → ℝ} (N0 : ∀ z, 0 ≤ N z) (G : Good N Γ r m U s (γr + c ^ 2 * q / 2)) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (q0 : 0 ≤ q) (g1 : 0 ≤ γr) (c0 : 0 < c) (hj : Order n Sh ν j) :
    Strong.{w} N Γ (m.tilted fun x => -U x) s n ν Kh c γr (γr + c ^ 2 * q / 2) j := by
  obtain ⟨g, W, S, a, κ, K, L, C, d, T, hd, q1, q2⟩ := G
  obtain ⟨e₀, ce, P, -, X⟩ := kit T B iso q0 g1 c0 hj
  have pp := P.prob
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = γr + c ^ 2 * q / 2 := ⟨_, rfl⟩
  rw [← hγ] at T X ⊢
  have γ0 := T.conf.γ0
  have V0 := Vq_nonneg T.conf
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  have Qd := quad_of_sys Y
  have es : ∀ e, 0 < e → e ≤ e₀ → Sk s n ν (small h₀ Kh) c γr e = Sk s n ν Kh c γr e := fun e k1 k2 => by
    unfold Sk; rw [small_eq (by positivity) ((by gcongr : c * e ≤ c * e₀).trans ce)]
  intro f hf p A hp
  have ef : ∫ z : E × E, f z.1 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂m.tilted fun x => -U x := mean_fst P f
  refine ⟨?_, fun φ t e θ θ0 => ?_⟩
  · obtain ⟨φ, t, q⟩ := X.solv _ (test_swap hd q2 hf)
    exact ⟨φ, test_swap hd q1 t, fun z => by rw [q, ef]⟩
  have t' := test_swap hd q2 t
  have tq : Test (Vq a W) Γ fun z => φ z ^ 2 := test_sq V0 t'
  have tG := grad_test V0 t'
  have tΘ : Test (Vq a W) Γ fun z => 2 * γ * ‖gv φ z‖ ^ 2 := ⟨tG.1.smul (2 * γ), fun g hg z => by simp only [tG.2 g hg z]⟩
  have eG : ∀ z, gen s γ (fun y => φ y ^ 2) z - 2 * φ z * gen s γ φ z = 2 * γ * ‖gv φ z‖ ^ 2 := fun z => by
    rw [gen_sq Qd t'.1 s γ z, gv_norm]; simp only [CurveTaylor.dir]; ring
  obtain ⟨F0, gr⟩ := grow_swap (f := fun z : E × E => f z.1) N0 V0 hd q2 hp (∫ x, f x ∂m.tilted fun x => -U x)
  have I0 : 0 ≤ ∫ z, 2 * γ * ‖gv φ z‖ ^ 2 ∂(m.tilted fun x => -U x).prod (stdGaussian E) :=
    integral_nonneg fun z => by positivity
  obtain ⟨θ₁, θ₁0, H⟩ := Kit.main.{w} X t' tq tΘ eG I0 F0 fun z => by rw [e]; exact gr z
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = min θ₁ (θ / d) := ⟨_, rfl⟩
  have θ'0 : 0 < θ' := by rw [hθ']; positivity
  have θd : θ' * d ≤ θ := by
    have : θ' ≤ θ / d := by rw [hθ']; exact min_le_right _ _
    exact (le_div_iff₀ hd).mp this
  obtain ⟨e₂, e20, e21, D, D0, J⟩ := H θ' θ'0 (by rw [hθ']; exact min_le_left _ _)
  refine ⟨e₂, e20, e21.trans X.e1, D * exp θ, by positivity, fun t t0 h2 => ?_⟩
  have o1 : 1 ≤ exp θ := one_le_exp θ0.le
  obtain ⟨J1, J2⟩ := J t t0 h2
  rw [es t t0 (h2.trans e21)] at J1 J2
  constructor
  · intro μ hμ sμ
    obtain ⟨-, i, b⟩ := J1 μ hμ sμ
    simp only [e] at b
    have i' : Integrable (fun z : E × E => f z.1) μ := by
      have := i.add (integrable_const (∫ x, f x ∂m.tilted fun x => -U x))
      exact this.congr (.of_forall fun z => by change gen s γ φ z + _ = f z.1; rw [e]; ring)
    rw [integral_sub i' (integrable_const _), integral_const, probReal_univ, one_smul] at b
    exact ⟨i', b.trans (by gcongr; exact le_mul_of_one_le_right D0 o1)⟩
  · intro Ω m0 Q _ ℱ x p₀ hc B₀ B1 hB k hk
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have av : (fun o => (∑ i ∈ range k, gen s γ φ (x (i + 1) o)) / k) =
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

end RTS.StrnSpace
