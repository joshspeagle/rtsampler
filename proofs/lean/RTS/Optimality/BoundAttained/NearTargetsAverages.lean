import RTS.Optimality.BoundAttained.NearTargetsSums

/-!
# Averages along a chain at all targets near a given one (paper: `thm:optimal`)

The kernels `k t e` have the properties `KitP`, with the generator `G + t H` at the target `π_t`. Write `h = e ^ 2` and `T = n h`.
* `moment`: the means of the weight and of the energy stay bounded along the chain, for every start.
* `main`: the average of `G φ` is `-t ∫ H φ dρ` up to an error with the norm
  `(∫ Θ dρ / T) ^ (1/2) + C B₀ (1/T + e^j + t² + |t|/√T + (|t|/T) ^ (1/2))` in `L²`.
The proof is that of `StrnMean.Kit.main`, with the additional term `t H φ`. The sums along the chain are in `LamKitSum`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.LamKit

open StepExpansion GrowWeight StrnCut LamDefs LamKitCut LamKitSum TavgChain TavgCore TavgPack TavgMain
open StrnMean (mem1 mem2 sqrt_le_one_add)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {p : E → E} {φ g Θ : E × E → ℝ} {ρ : Measure (E × E)} {k : ℝ → ℝ → Kernel (E × E) (E × E)} {G : (E × E → ℝ) → E × E → ℝ}
  {e₀ θ : ℝ} {j : ℕ}

/-- **The means of the weight and of the energy stay bounded** along the chain, for every start and uniformly in `t`, `e` and the number of steps. -/
theorem moment (K : KitP V ρ k G p e₀ j) : ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₂, 0 < e₂ ∧ e₂ ≤ e₀ ∧ ∃ C, 1 ≤ C ∧
    ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₂ →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E)
        (p₀ : Measure (E × E)), Chain Q ℱ (k t e) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
        ∫⁻ z, ENNReal.ofReal (wt θ (e ^ 2) (V z)) ∂p₀ ≤ ENNReal.ofReal B₀ →
        Wt V Q x θ (e ^ 2) (C * B₀) ∧ ∀ i, Integrable (fun o => V (x i o)) Q ∧ ∫ o, V (x i o) ∂Q ≤ C * B₀ := by
  obtain ⟨θ₀, θ₀0, F⟩ := K.drift
  refine ⟨θ₀, θ₀0, fun θ θ0 hθ => ?_⟩
  obtain ⟨e₁, e10, e11, c₁, c10, D, D0, dr⟩ := F θ θ0 hθ
  have mk := K.markov
  have V0 := K.V0
  have mV := K.cV.measurable
  have qD : 0 ≤ D / c₁ := by positivity
  refine ⟨min (min e₀ e₁) (min θ (1 / (1 + c₁))), lt_min (lt_min K.e0 e10) (lt_min θ0 (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), (1 + D / c₁) * (1 + θ⁻¹), ?_, fun t ht e e0 he {Ω m0} Q _ ℱ x p₀ hc B₀ B1 hB => ?_⟩
  · have : 0 ≤ θ⁻¹ := by positivity
    nlinarith
  have k1 : e ≤ e₁ := he.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k2 : e ≤ θ := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e1 := k1.trans e11
  have h0 : 0 < e ^ 2 := by positivity
  have hs : e ^ 2 ≤ e := by nlinarith
  have ch : c₁ * e ^ 2 < 1 := by
    have a := (le_div_iff₀ (by positivity)).mp (he.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [mul_le_mul_of_nonneg_left hs c10.le]
  have W0 : ∀ z, 0 ≤ wt θ (e ^ 2) (V z) := fun z => (wt_pos h0 (V0 z)).le
  have mW : Measurable fun z => wt θ (e ^ 2) (V z) := (wt_meas θ _).comp mV
  have B00 : 0 ≤ B₀ := by linarith
  have Mb : B₀ + D / c₁ ≤ (1 + D / c₁) * B₀ := by nlinarith
  have mom : ∀ i, Integrable (fun o => wt θ (e ^ 2) (V (x i o))) Q ∧ ∫ o, wt θ (e ^ 2) (V (x i o)) ∂Q ≤ (1 + D / c₁) * B₀ := fun i => by
    have := drift_chain mW W0 c10 D0 h0 ch.le (dr t ht e e0 k1) hc B00 hB i
    obtain ⟨a, b⟩ := of_lint (mW.comp (meas hc i)) (fun o => W0 _) (by linarith) this
    exact ⟨a, b.trans Mb⟩
  have up : (1 + D / c₁) * B₀ ≤ (1 + D / c₁) * (1 + θ⁻¹) * B₀ := by
    have : 0 ≤ (1 + D / c₁) * θ⁻¹ * B₀ := by positivity
    linarith
  refine ⟨⟨?_, fun i => ⟨(mom i).1, (mom i).2.trans up⟩⟩, fun i => ?_⟩
  · have : 0 ≤ D / c₁ * B₀ := by positivity
    linarith
  · have vw : ∀ z, |V z| ≤ θ⁻¹ * wt θ (e ^ 2) (V z) := fun z => by
      have a := pow_le_wt (θ := θ) h0 (V0 z) one_pos (by push_cast; linarith)
      rw [Nat.cast_one, div_one, pow_one] at a
      rw [abs_of_nonneg (V0 z), le_inv_mul_iff₀ θ0]
      linarith
    obtain ⟨a, b⟩ := mem1 (meas hc i) mV (by positivity : 0 ≤ θ⁻¹) (mom i).1 (mom i).2 vw
    refine ⟨a, (le_abs_self _).trans (b.trans ?_)⟩
    have : 0 ≤ (1 + D / c₁) * B₀ := by positivity
    linarith

/-- **Averages from every start at the target `π_t`**, uniformly in `|t| ≤ 1`. The average of `G φ` over the time `T = n e²` is `-t ∫ H φ dρ` up to an
error with the norm `(∫ Θ dρ / T) ^ (1/2) + C B₀ (1/T + e^j + t² + |t|/√T + (|t|/T) ^ (1/2))` in `L²`, where `Θ = G φ² - 2 φ G φ` and `B₀` bounds the mean of
the weight at the start. -/
theorem main (K : KitP V ρ k G p e₀ j) (hφ : Test V {0} φ) (tΘ : Test V {0} Θ) (hΘ : ∀ z, G (fun y => φ y ^ 2) z - 2 * φ z * G φ z = Θ z)
    (Θ0 : 0 ≤ ∫ z, Θ z ∂ρ) {q : ℕ} {A₀ : ℝ} (A00 : 0 ≤ A₀) (hp : ∀ z, |G φ z| ≤ A₀ * (1 + V z) ^ q) :
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₂, 0 < e₂ ∧ e₂ ≤ e₀ ∧ ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₂ →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E)
        (p₀ : Measure (E × E)), Chain Q ℱ (k t e) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
        ∫⁻ z, ENNReal.ofReal (wt θ (e ^ 2) (V z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ n : ℕ, 0 < n →
        MemLp (fun o => (∑ i ∈ range n, G φ (x (i + 1) o)) / n) 2 Q ∧
        nm Q (fun o => (∑ i ∈ range n, G φ (x (i + 1) o)) / n + t * ∫ z, Hp p φ z ∂ρ) ≤ √((∫ z, Θ z ∂ρ) / (n * e ^ 2)) +
          C * (B₀ * (1 / (n * e ^ 2) + e ^ j + t ^ 2 + |t| / √(n * e ^ 2) + √(|t| / (n * e ^ 2)))) := by
  have V0 := K.V0
  have mV := K.cV.measurable
  have mg : Measurable (G φ) := (K.tG φ hφ).1.1.continuous.measurable
  obtain ⟨θ₀, θ₀0, F⟩ := moment.{w} K
  refine ⟨θ₀, θ₀0, fun θ θ0 hθ => ?_⟩
  obtain ⟨e₂, e20, e21, C₀, C01, h₀⟩ := F θ θ0 hθ
  obtain ⟨A₁, A10, h₁⟩ := core.{w} K hφ θ0
  obtain ⟨e₃, e30, e31, A₂, A20, h₂⟩ := slow.{w} K (K.tH φ hφ) θ0
  obtain ⟨A₃, A30, h₃⟩ := fine.{w} K hφ tΘ hΘ Θ0 θ0
  obtain ⟨e₄, e40, e41, C₄, C40, h₄⟩ := poly V0 (half_pos θ0) A00 hp
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ z, Θ z ∂ρ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫ z, Hp p φ z ∂ρ := ⟨_, rfl⟩
  rw [← hZ] at h₃ Θ0 ⊢
  rw [← hH] at h₂ ⊢
  refine ⟨min e₂ (min e₃ e₄), lt_min e20 (lt_min e30 e40), (min_le_left _ _).trans e21, (A₁ + (2 + 3 * A₃) + C₄ + A₂) * C₀, by positivity,
    fun t ht e e0 he {Ω m0} Q _ ℱ x p₀ hc B₀ B1 hB n hn => ?_⟩
  have k2 := he.trans (min_le_left _ _)
  have k3 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 := he.trans ((min_le_right _ _).trans (min_le_right _ _))
  have k0 := k2.trans e21
  have e1 := k0.trans K.e1
  have h0 : 0 < e ^ 2 := by positivity
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨M, hM'⟩ : ∃ M, M = C₀ * B₀ := ⟨_, rfl⟩
  have hM : Wt V Q x θ (e ^ 2) M := by rw [hM']; exact (h₀ t ht e e0 k2 Q ℱ x p₀ hc B₀ B1 hB).1
  have M1 := hM.1
  have M0 : 0 ≤ M := by linarith
  have sM : √M ≤ M := by rw [sqrt_le_left M0]; nlinarith
  obtain ⟨L₁, b₁⟩ := h₁ t ht e e0 k0 Q ℱ x p₀ hc M hM n hn
  obtain ⟨L₂, b₂⟩ := h₂ t ht e e0 k3 Q ℱ x p₀ hc M hM n hn
  have b₃ := h₃ t ht e e0 k0 Q ℱ x p₀ hc M hM n
  have a4 := nm_avg (fun i => mem2 (a := fun z => G φ z - tr V e (G φ) z) (A := C₄ * e ^ 4) (meas hc i)
    (mg.sub (tr_meas mV mg e)) (by positivity) h0 V0 (hM.2 i).1 (hM.2 i).2 fun z => (h₄ e e0 k4 z).2) hn
  have a5 := nm_avg (fun i => mem2 (meas hc i) mg C40 h0 V0 (hM.2 i).1 (hM.2 i).2 fun z => (h₄ e e0 k4 z).1) hn
  refine ⟨a5.1, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * e ^ 2 := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have δ0 : 0 ≤ e ^ j := by positivity
  rw [← hT] at b₁ b₂ b₃ ⊢
  have b₅ := sqrt_parts T0 M1 Θ0 δ0 (abs_nonneg t) A30 b₃
  -- the decomposition
  have key : ∀ o, (∑ i ∈ range n, G φ (x (i + 1) o)) / n + t * H =
      (∑ i ∈ range n, (tr V e (G φ) (x (i + 1) o) + t * tr V e (Hp p φ) (x (i + 1) o))) / n +
        (∑ i ∈ range n, (G φ (x (i + 1) o) - tr V e (G φ) (x (i + 1) o))) / n - t * ((∑ i ∈ range n, tr V e (Hp p φ) (x (i + 1) o)) / n - H) := fun o => by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    field_simp; ring
  simp only [key]
  have m1 := L₂.const_mul t
  refine (nm_sub (L₁.add a4.1) m1).trans ((add_le_add (nm_add L₁ a4.1) le_rfl).trans ?_)
  rw [nm_smul]
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / T + e ^ j + t ^ 2 + |t| / √T + √(|t| / T) := ⟨_, rfl⟩
  have t0 := abs_nonneg t
  have r1 : 0 ≤ 1 / T := by positivity
  have r2 : 0 ≤ |t| / √T := by positivity
  have r3 : 0 ≤ √(|t| / T) := by positivity
  have r4 := sq_nonneg t
  rw [← hR]
  have d1 : A₁ * √M * (1 / T + e ^ j) ≤ A₁ * M * R := by gcongr; linarith
  have d2 : C₄ * e ^ 4 * √M ≤ C₄ * M * R := by
    have pw : e ^ 4 ≤ e ^ j := pow_le_pow_of_le_one e0.le e1 (by have := K.hj; omega)
    calc _ ≤ C₄ * e ^ j * M := by gcongr
      _ = C₄ * M * e ^ j := by ring
      _ ≤ _ := by gcongr; linarith
  have d3 : |t| * nm Q (fun o => (∑ i ∈ range n, tr V e (Hp p φ) (x (i + 1) o)) / n - H) ≤ A₂ * M * R := by
    have u : |t| * (1 / T + 1 / √T + e ^ j + |t|) ≤ R := by
      have u1 : |t| * (1 / T) ≤ 1 / T := mul_le_of_le_one_left r1 ht
      have u2 : |t| * e ^ j ≤ e ^ j := mul_le_of_le_one_left δ0 ht
      have u3 : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
      have u4 : |t| * (1 / √T) = |t| / √T := by ring
      calc _ = |t| * (1 / T) + |t| * (1 / √T) + |t| * e ^ j + |t| * |t| := by ring
        _ ≤ 1 / T + |t| / √T + e ^ j + t ^ 2 := by rw [u3, u4]; linarith
        _ ≤ _ := by linarith
    calc _ ≤ |t| * (A₂ * √M * (1 / T + 1 / √T + e ^ j + |t|)) := by gcongr
      _ = A₂ * √M * (|t| * (1 / T + 1 / √T + e ^ j + |t|)) := by ring
      _ ≤ _ := by gcongr
  have d4 : (2 + 3 * A₃) * M * (1 / T + e ^ j + √(|t| / T)) ≤ (2 + 3 * A₃) * M * R := by gcongr; linarith
  have fin : (A₁ + (2 + 3 * A₃) + C₄ + A₂) * C₀ * (B₀ * R) = (A₁ * M + (2 + 3 * A₃) * M + C₄ * M + A₂ * M) * R := by rw [hM']; ring
  rw [fin]
  linarith [a4.2]

end RTS.LamKit
