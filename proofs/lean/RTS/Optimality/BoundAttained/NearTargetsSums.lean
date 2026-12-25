import RTS.Optimality.BoundAttained.NearTargetsTruncated
import RTS.Optimality.StrongBatchNoise.StrongNoiseWeightAverages

/-!
# Sums along a chain at all targets near a given one (paper: `thm:optimal`)

`KitP` lists what is used about the kernels `k t e` for the step `h = e ^ 2` at the target `π_t ∝ exp (-U - t ψ)`: the generator is `G + t H` with
`H = Hp p`, the Poisson equation of `G` has solutions, and the weight `(1 + h V) ^ (θ / h)` contracts. All constants are uniform in `|t| ≤ 1`.
Write `T = n h`, and let `ρ` be the law for which the equation of `G` is solved. `Wt` says that the means of the weight along the chain are bounded.
* `core`: the average of `G φ + t H φ` consists of the end terms, the martingale and the remainder.
* `slow`: the average of a function of slow growth, cut to zero where `h V > 1`, differs from its mean under `ρ` by `O(1/T + 1/√T + e^j + |t|)` in `L²`.
* `fine`: the sum of the variances is at most `T ∫ Θ dρ + O(1 + T (e^j + |t|))` with `Θ = G φ² - 2 φ G φ`.
The module `LamKit` combines them.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.LamKitSum

open StepExpansion GrowWeight StrnCut LamDefs LamKitCut TavgChain TavgCore TavgPack TavgMain
open StrnMean (mem1 mem2 sqrt_le_one_add)
open ReversibleChain (Chain)

universe w

section norm

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {f g : Ω → ℝ}

theorem nm_sub (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) : nm Q (fun o => f o - g o) ≤ nm Q f + nm Q g := by
  have := nm_add hf (hg.const_mul (-1))
  rw [nm_smul, abs_neg, abs_one, one_mul] at this
  refine (le_of_eq (congrArg _ (funext fun o => ?_))).trans this
  ring

/-- An average has at most the largest norm of its terms. -/
theorem nm_avg [IsProbabilityMeasure Q] {a : ℕ → Ω → ℝ} {c : ℝ} (ha : ∀ i, MemLp (a i) 2 Q ∧ nm Q (a i) ≤ c) {n : ℕ} (hn : 0 < n) :
    MemLp (fun o => (∑ i ∈ range n, a (i + 1) o) / n) 2 Q ∧ nm Q (fun o => (∑ i ∈ range n, a (i + 1) o) / n) ≤ c := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (fun o => (∑ i ∈ range n, a (i + 1) o) / n) = fun o => (n : ℝ)⁻¹ * ∑ i ∈ range n, a (i + 1) o :=
    funext fun o => by rw [div_eq_inv_mul]
  rw [e]
  refine ⟨(memLp_finsetSum _ fun i _ => (ha (i + 1)).1).const_mul _, ?_⟩
  rw [nm_smul, abs_of_pos (inv_pos.mpr n0), inv_mul_le_iff₀ n0]
  exact nm_sum (fun i => (ha (i + 1)).1) (fun i => (ha (i + 1)).2) n

end norm

/-- The martingale term. `T` is the time, `δ` the order of the step, and `τ = |t|`. -/
theorem sqrt_parts {T M Z δ τ A S : ℝ} (T0 : 0 < T) (M1 : 1 ≤ M) (Z0 : 0 ≤ Z) (δ0 : 0 ≤ δ) (τ0 : 0 ≤ τ) (A0 : 0 ≤ A)
    (hS : S ≤ T * Z + A * M + T * (A * (δ + τ) * M)) : √S / T ≤ √(Z / T) + (2 + 3 * A) * M * (1 / T + δ + √(τ / T)) := by
  have M0 : 0 ≤ M := by linarith
  have s1 : √S ≤ √(T * Z) + (1 + A * M) + (1 + T * (A * δ * M)) + √(A * M) * √(T * τ) := by
    have e : T * Z + A * M + T * (A * (δ + τ) * M) = T * Z + A * M + T * (A * δ * M) + A * M * (T * τ) := by ring
    rw [e] at hS
    refine (sqrt_le_sqrt hS).trans ((sqrt_split (by positivity) (by positivity)).trans ?_)
    rw [sqrt_mul (by positivity)]
    refine add_le_add ((sqrt_split (by positivity) (by positivity)).trans (add_le_add ?_ (sqrt_le_one_add (by positivity)))) le_rfl
    exact (sqrt_split (by positivity) (by positivity)).trans (add_le_add le_rfl (sqrt_le_one_add (by positivity)))
  have s2 : √(T * Z) / T = √(Z / T) := by
    rw [show Z / T = T * Z / T ^ 2 by field_simp, sqrt_div (by positivity), sqrt_sq T0.le]
  have s3 : √(T * τ) / T = √(τ / T) := by
    rw [show τ / T = T * τ / T ^ 2 by field_simp, sqrt_div (by positivity), sqrt_sq T0.le]
  have s4 : √(A * M) ≤ (1 + A) * M := (sqrt_le_one_add (by positivity)).trans (by nlinarith)
  obtain ⟨r, hr⟩ : ∃ r, r = √(τ / T) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have q0 : 0 ≤ 1 / T := by positivity
  calc √S / T ≤ (√(T * Z) + (1 + A * M) + (1 + T * (A * δ * M)) + √(A * M) * √(T * τ)) / T := by gcongr
    _ = √(T * Z) / T + (2 + A * M) * (1 / T) + A * δ * M + √(A * M) * (√(T * τ) / T) := by field_simp; ring
    _ ≤ √(Z / T) + (2 + A) * M * (1 / T) + A * M * δ + (1 + A) * M * r := by
      rw [s2, s3, ← hr]
      have a1 : (2 + A * M) * (1 / T) ≤ (2 + A) * M * (1 / T) := by gcongr; nlinarith
      have a2 : √(A * M) * r ≤ (1 + A) * M * r := by gcongr
      linarith
    _ ≤ _ := by
      rw [← hr]
      have b1 : 0 ≤ A * M * (1 / T) := by positivity
      have b2 : 0 ≤ (2 + 2 * A) * M * δ := by positivity
      have b3 : 0 ≤ (1 + 2 * A) * M * r := by positivity
      linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {p : E → E} {φ g Θ : E × E → ℝ} {ρ : Measure (E × E)} {k : ℝ → ℝ → Kernel (E × E) (E × E)} {G : (E × E → ℝ) → E × E → ℝ}
  {e₀ θ : ℝ} {j : ℕ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The means of the weight along the chain are at most `M`. -/
def Wt {Ω : Type*} [MeasurableSpace Ω] (V : E × E → ℝ) (Q : Measure Ω) (x : ℕ → Ω → E × E) (θ h M : ℝ) : Prop :=
  1 ≤ M ∧ ∀ i, Integrable (fun o => wt θ h (V (x i o))) Q ∧ ∫ o, wt θ h (V (x i o)) ∂Q ≤ M

/-- **The average of `G φ + t H φ`**, with both functions cut: the end terms, the remainder and the martingale. -/
theorem core (K : KitP V ρ k G p e₀ j) (hφ : Test V {0} φ) (θ0 : 0 < θ) : ∃ A, 0 ≤ A ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ →
    ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E)
      (p₀ : Measure (E × E)), Chain Q ℱ (k t e) p₀ x → ∀ M, Wt V Q x θ (e ^ 2) M → ∀ n : ℕ, 0 < n →
      MemLp (fun o => (∑ i ∈ range n, (tr V e (G φ) (x (i + 1) o) + t * tr V e (Hp p φ) (x (i + 1) o))) / n) 2 Q ∧
      nm Q (fun o => (∑ i ∈ range n, (tr V e (G φ) (x (i + 1) o) + t * tr V e (Hp p φ) (x (i + 1) o))) / n) ≤
        A * √M * (1 / (n * e ^ 2) + e ^ j) + √(∑ i ∈ range n, ∫ o, vc (k t e) (tr V e φ) (x (i + 1) o) ∂Q) / (n * e ^ 2) := by
  have mk := K.markov
  have V0 := K.V0
  have mV := K.cV.measurable
  have mφ : Measurable φ := hφ.1.1.continuous.measurable
  have mg : Measurable (G φ) := (K.tG φ hφ).1.1.continuous.measurable
  have mh : Measurable (Hp p φ) := (K.tH φ hφ).1.1.continuous.measurable
  obtain ⟨A₁, A10, hA₁⟩ := hφ.1.slow' (θ / 2 / 2) (by positivity)
  obtain ⟨C₂, C20, h₂⟩ := step K hφ (half_pos θ0)
  refine ⟨2 * A₁ + C₂, by positivity, fun t ht e e0 he {Ω m0} Q _ ℱ x p₀ hc M hM n hn => ?_⟩
  have h0 : 0 < e ^ 2 := by positivity
  have mu := tr_meas mV mφ e
  have pj : e ^ (2 + j) = e ^ 2 * e ^ j := pow_add _ _ _
  obtain ⟨r, hr⟩ : ∃ r : E × E → ℝ, ∀ z, r z = act (k t e) (tr V e φ) z - (tr V e φ z + e ^ 2 * (tr V e (G φ) z + t * tr V e (Hp p φ) z)) :=
    ⟨_, fun z => rfl⟩
  have mr : Measurable r := by
    rw [funext hr]
    exact (GrowBias.act_meas (k t e) mu).sub (mu.add (((tr_meas mV mg e).add ((tr_meas mV mh e).const_mul t)).const_mul _))
  have a1 := fun i => mem2 (meas hc i) mu A10 h0 V0 (hM.2 i).1 (hM.2 i).2 (tr_le V0 e0 (by positivity) A10 hA₁)
  have a2 := fun i => mem2 (A := C₂ * e ^ (2 + j)) (meas hc i) mr (by positivity) h0 V0 (hM.2 i).1 (hM.2 i).2
    fun z => by rw [hr]; exact h₂ t ht e e0 he z
  obtain ⟨L, bd⟩ := mse hc mu (fun i => (a1 i).1) (F := fun z => tr V e (G φ) z + t * tr V e (Hp p φ) z) (r := r) (β := 0) h0
    (fun z => by change act (k t e) (tr V e φ) z - tr V e φ z = _; rw [hr]; ring) (fun i => (a2 i).1) hn
  refine ⟨L, bd.trans ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n3 : nm Q (fun o => ∑ i ∈ range n, r (x (i + 1) o)) ≤ n * e ^ 2 * (C₂ * e ^ j * √M) := by
    refine (nm_sum (f := fun i o => r (x (i + 1) o)) (fun i => (a2 (i + 1)).1) (fun i => (a2 (i + 1)).2) n).trans (le_of_eq ?_)
    rw [pj]; ring
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * e ^ 2 := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = √(∑ i ∈ range n, ∫ o, vc (k t e) (tr V e φ) (x (i + 1) o) ∂Q) := ⟨_, rfl⟩
  rw [← hS, ← hT, abs_zero, zero_add]
  rw [← hT] at n3
  calc _ ≤ (A₁ * √M + A₁ * √M + T * (C₂ * e ^ j * √M) + S) / T := by
        gcongr
        · exact (a1 (n + 1)).2
        · exact (a1 1).2
    _ = 2 * A₁ * √M * (1 / T) + C₂ * √M * e ^ j + S / T := by field_simp; ring
    _ ≤ _ := by
      have b1 : 0 ≤ 2 * A₁ * √M * e ^ j := by positivity
      have b2 : 0 ≤ C₂ * √M * (1 / T) := by positivity
      linarith

/-- **The average of a function of slow growth**, cut to zero where `h V > 1`, is close to its mean under `ρ` in `L²`. -/
theorem slow (K : KitP V ρ k G p e₀ j) (hg : Test V {0} g) (θ0 : 0 < θ) : ∃ e₃, 0 < e₃ ∧ e₃ ≤ e₀ ∧ ∃ A, 0 ≤ A ∧
    ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₃ →
    ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E)
      (p₀ : Measure (E × E)), Chain Q ℱ (k t e) p₀ x → ∀ M, Wt V Q x θ (e ^ 2) M → ∀ n : ℕ, 0 < n →
      MemLp (fun o => (∑ i ∈ range n, tr V e g (x (i + 1) o)) / n - ∫ z, g z ∂ρ) 2 Q ∧
      nm Q (fun o => (∑ i ∈ range n, tr V e g (x (i + 1) o)) / n - ∫ z, g z ∂ρ) ≤
        A * √M * (1 / (n * e ^ 2) + 1 / √(n * e ^ 2) + e ^ j + |t|) := by
  have mk := K.markov
  have V0 := K.V0
  have mV := K.cV.measurable
  obtain ⟨χ, tχ, hχ⟩ := K.solv g hg
  have mχ : Measurable χ := tχ.1.1.continuous.measurable
  have mh : Measurable (Hp p χ) := (K.tH χ tχ).1.1.continuous.measurable
  have tG := K.tG χ tχ
  have sΘ : Slow V fun y => G (fun y => χ y ^ 2) y - 2 * χ y * G χ y := by
    have a := (K.tG _ (ExplGrad.test_sq V0 tχ)).1.slow'.add (((tχ.1.slow').mul tG.1.slow').const_mul (-2))
    exact a.mono fun z => le_of_eq (congrArg _ (by ring))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ z, g z ∂ρ := ⟨_, rfl⟩
  obtain ⟨A₁, A10, h₁⟩ := core.{w} K tχ θ0
  obtain ⟨A₂, A20, h₂⟩ := sΘ (θ / 2) (half_pos θ0)
  obtain ⟨C₂, C20, h₂'⟩ := var K tχ θ0
  obtain ⟨A₃, A30, h₃⟩ := (K.tH χ tχ).1.slow' (θ / 2 / 2) (by positivity)
  obtain ⟨e₄, e40, e41, C₄, C40, h₄⟩ := poly (f := fun _ : E × E => (1 : ℝ)) V0 (half_pos θ0) zero_le_one (p := 0) fun z => by simp
  refine ⟨min e₀ e₄, lt_min K.e0 e40, min_le_left _ _, A₁ + (1 + (A₂ + C₂)) + A₃ + |Z| * C₄, by positivity,
    fun t ht e e0 he {Ω m0} Q _ ℱ x p₀ hc M hM n hn => ?_⟩
  have k0 := he.trans (min_le_left _ _)
  have k4 := he.trans (min_le_right _ _)
  have e1 := k0.trans K.e1
  have h0 : 0 < e ^ 2 := by positivity
  have M0 : 0 ≤ M := by linarith [hM.1]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨L₁, b₁⟩ := h₁ t ht e e0 k0 Q ℱ x p₀ hc M hM n hn
  have a3 := nm_avg (fun i => mem2 (meas hc i) (tr_meas mV mh e) A30 h0 V0 (hM.2 i).1 (hM.2 i).2 (tr_le V0 e0 (by positivity) A30 h₃)) hn
  have a4 := nm_avg (fun i => mem2 (a := fun z => 1 - tr V e (fun _ => 1) z) (A := C₄ * e ^ 4) (meas hc i)
    (measurable_const.sub (tr_meas mV measurable_const e)) (by positivity) h0 V0 (hM.2 i).1 (hM.2 i).2 fun z => (h₄ e e0 k4 z).2) hn
  -- the variance
  have vb : ∀ i, ∫ o, vc (k t e) (tr V e χ) (x i o) ∂Q ≤ (A₂ + C₂) * M * e ^ 2 := fun i => by
    have pt : ∀ z, |vc (k t e) (tr V e χ) z| ≤ (A₂ + C₂) * e ^ 2 * wt θ (e ^ 2) (V z) := fun z => by
      have a := h₂' t ht e e0 k0 z
      have b := tr_le V0 e0 θ0.le A20 h₂ z
      have w0 := (wt_pos (θ := θ) h0 (V0 z)).le
      have c := abs_add_le (vc (k t e) (tr V e χ) z - e ^ 2 * tr V e (fun y => G (fun y => χ y ^ 2) y - 2 * χ y * G χ y) z)
        (e ^ 2 * tr V e (fun y => G (fun y => χ y ^ 2) y - 2 * χ y * G χ y) z)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg h0.le] at c
      have pw : e ^ (2 + j) ≤ e ^ 2 := pow_le_pow_of_le_one e0.le e1 (by omega)
      refine c.trans ?_
      calc _ ≤ C₂ * e ^ 2 * wt θ (e ^ 2) (V z) + e ^ 2 * (A₂ * wt θ (e ^ 2) (V z)) := by gcongr; exact a.trans (by gcongr)
        _ = _ := by ring
    have mv : Measurable (vc (k t e) (tr V e χ)) := by
      have mu := tr_meas mV mχ e
      exact (GrowBias.act_meas (k t e) (mu.pow_const 2)).sub ((GrowBias.act_meas (k t e) mu).pow_const 2)
    refine (le_abs_self _).trans ((mem1 (meas hc i) mv (by positivity) (hM.2 i).1 (hM.2 i).2 pt).2.trans (le_of_eq (by ring)))
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * e ^ 2 := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have vs : √(∑ i ∈ range n, ∫ o, vc (k t e) (tr V e χ) (x (i + 1) o) ∂Q) / T ≤ (1 + (A₂ + C₂)) * √M * (1 / √T) := by
    have a : ∑ i ∈ range n, ∫ o, vc (k t e) (tr V e χ) (x (i + 1) o) ∂Q ≤ (A₂ + C₂) * M * T := by
      refine (sum_le_sum fun i _ => vb (i + 1)).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul, hT]; ring
    have b : √((A₂ + C₂) * M * T) = √(A₂ + C₂) * √M * √T := by rw [sqrt_mul (by positivity), sqrt_mul (by positivity)]
    have c : √T / T = 1 / √T := by
      have := mul_self_sqrt T0.le
      field_simp; linarith [sq_sqrt T0.le]
    calc _ ≤ √(A₂ + C₂) * √M * √T / T := by rw [← b]; gcongr
      _ = √(A₂ + C₂) * √M * (√T / T) := by ring
      _ ≤ _ := by rw [c]; gcongr; exact sqrt_le_one_add (by positivity)
  rw [← hT] at b₁ ⊢
  -- the decomposition
  have key : ∀ o, (∑ i ∈ range n, tr V e g (x (i + 1) o)) / n - Z =
      (∑ i ∈ range n, (tr V e (G χ) (x (i + 1) o) + t * tr V e (Hp p χ) (x (i + 1) o))) / n -
        t * ((∑ i ∈ range n, tr V e (Hp p χ) (x (i + 1) o)) / n) - Z * ((∑ i ∈ range n, (1 - tr V e (fun _ => 1) (x (i + 1) o))) / n) := fun o => by
    have q : ∀ z, tr V e g z = tr V e (G χ) z + Z * tr V e (fun _ => 1) z := fun z => by
      unfold tr; split_ifs
      · rw [hχ, hZ]; ring
      · ring
    simp only [q, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    field_simp; ring
  rw [← hZ]
  simp only [key]
  have m1 := a3.1.const_mul t
  have m2 := a4.1.const_mul Z
  refine ⟨(L₁.sub m1).sub m2, (nm_sub (L₁.sub m1) m2).trans ((add_le_add (nm_sub L₁ m1) le_rfl).trans ?_)⟩
  rw [nm_smul, nm_smul]
  have sM : 0 ≤ √M := sqrt_nonneg M
  have c1 : |t| * nm Q (fun o => (∑ i ∈ range n, tr V e (Hp p χ) (x (i + 1) o)) / n) ≤ A₃ * √M * |t| := by
    rw [mul_comm]; gcongr; exact a3.2
  have c2 : |Z| * nm Q (fun o => (∑ i ∈ range n, (1 - tr V e (fun _ => 1) (x (i + 1) o))) / n) ≤ |Z| * C₄ * √M * e ^ j := by
    have pw : e ^ 4 ≤ e ^ j := pow_le_pow_of_le_one e0.le e1 (by have := K.hj; omega)
    calc _ ≤ |Z| * (C₄ * e ^ j * √M) := by gcongr; exact a4.2.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / T + 1 / √T + e ^ j + |t| := ⟨_, rfl⟩
  have r1 : 0 ≤ 1 / T := by positivity
  have r2 : 0 ≤ 1 / √T := by positivity
  have r3 : 0 ≤ e ^ j := by positivity
  have r4 := abs_nonneg t
  rw [← hR]
  have d1 : A₁ * √M * (1 / T + e ^ j) ≤ A₁ * √M * R := by gcongr; linarith
  have d2 : (1 + (A₂ + C₂)) * √M * (1 / √T) ≤ (1 + (A₂ + C₂)) * √M * R := by gcongr; linarith
  have d3 : A₃ * √M * |t| ≤ A₃ * √M * R := by gcongr; linarith
  have d4 : |Z| * C₄ * √M * e ^ j ≤ |Z| * C₄ * √M * R := by gcongr; linarith
  linarith

/-- **The sum of the variances** along the chain. -/
theorem fine (K : KitP V ρ k G p e₀ j) (hφ : Test V {0} φ) (tΘ : Test V {0} Θ) (hΘ : ∀ z, G (fun y => φ y ^ 2) z - 2 * φ z * G φ z = Θ z)
    (Θ0 : 0 ≤ ∫ z, Θ z ∂ρ) (θ0 : 0 < θ) : ∃ A, 0 ≤ A ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ →
    ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E)
      (p₀ : Measure (E × E)), Chain Q ℱ (k t e) p₀ x → ∀ M, Wt V Q x θ (e ^ 2) M → ∀ n : ℕ,
      ∑ i ∈ range n, ∫ o, vc (k t e) (tr V e φ) (x (i + 1) o) ∂Q ≤
        n * e ^ 2 * ∫ z, Θ z ∂ρ + A * M + n * e ^ 2 * (A * (e ^ j + |t|) * M) := by
  have mk := K.markov
  have V0 := K.V0
  have mV := K.cV.measurable
  have mφ : Measurable φ := hφ.1.1.continuous.measurable
  obtain ⟨χ, tχ, hχ⟩ := K.solv Θ tΘ
  have mχ : Measurable χ := tχ.1.1.continuous.measurable
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ z, Θ z ∂ρ := ⟨_, rfl⟩
  rw [← hZ] at Θ0 ⊢
  obtain ⟨A₁, A10, hA₁⟩ := hφ.1.slow' (θ / 2 / 2) (by positivity)
  obtain ⟨C₄, C40, h₄⟩ := var K hφ θ0
  obtain ⟨C₅, C50, h₅⟩ := step K tχ θ0
  obtain ⟨A₅, A50, hA₅⟩ := tχ.1.slow' (θ / 2) (half_pos θ0)
  obtain ⟨A₆, A60, hA₆⟩ := (K.tH χ tχ).1.slow' (θ / 2) (half_pos θ0)
  refine ⟨2 * A₅ + (C₄ + C₅) + A₆, by positivity, fun t ht e e0 he {Ω m0} Q _ ℱ x p₀ hc M hM n => ?_⟩
  have h0 : 0 < e ^ 2 := by positivity
  have M0 : 0 ≤ M := by linarith [hM.1]
  have mu := tr_meas mV mφ e
  have mt := tr_meas mV mχ e
  have a1 := fun i => mem2 (meas hc i) mu A10 h0 V0 (hM.2 i).1 (hM.2 i).2 (tr_le V0 e0 (by positivity) A10 hA₁)
  have a5 := fun i => mem1 (meas hc i) mt A50 (hM.2 i).1 (hM.2 i).2 (tr_le V0 e0 θ0.le A50 hA₅)
  have pj : e ^ (2 + j) = e ^ 2 * e ^ j := pow_add _ _ _
  obtain ⟨c, hc'⟩ : ∃ c, c = e ^ 2 * (A₆ * |t| + (C₄ + C₅) * e ^ j) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc']; positivity
  have pt : ∀ z, vc (k t e) (tr V e φ) z ≤ (e ^ 2 * Z + c * wt θ (e ^ 2) (V z)) + (act (k t e) (tr V e χ) z - tr V e χ z) := fun z => by
    have a := (abs_le.mp (h₄ t ht e e0 he z)).2
    have b := (abs_le.mp (h₅ t ht e e0 he z)).1
    simp only [hΘ] at a
    have u : tr V e Θ z ≤ Z + tr V e (G χ) z := by
      unfold tr
      split_ifs
      · rw [hχ, ← hZ]; linarith
      · linarith
    have v := mul_le_mul_of_nonneg_left u h0.le
    have w : -(t * tr V e (Hp p χ) z) ≤ |t| * (A₆ * wt θ (e ^ 2) (V z)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]; gcongr; exact tr_le V0 e0 θ0.le A60 hA₆ z
    have w' := mul_le_mul_of_nonneg_left w h0.le
    rw [hc']
    rw [pj] at a b
    linarith
  have v1 : ∀ i, ∫ o, vc (k t e) (tr V e φ) (x i o) ∂Q ≤ e ^ 2 * Z + c * M +
      (∫ o, tr V e χ (x (i + 1) o) ∂Q - ∫ o, tr V e χ (x i o) ∂Q) := fun i => by
    have mn := mean_next hc i mt (a5 (i + 1)).1
    have i1 : Integrable (fun o => act (k t e) (tr V e χ) (x i o)) Q := mn.1
    have q1 : ∫ o, tr V e χ (x (i + 1) o) ∂Q = ∫ o, act (k t e) (tr V e χ) (x i o) ∂Q := mn.2
    have i2 := (inc_sq hc i mu (a1 (i + 1)).1).1
    have i3 : Integrable (fun o => c * wt θ (e ^ 2) (V (x i o))) Q := (hM.2 i).1.const_mul _
    have i4 : Integrable (fun o => act (k t e) (tr V e χ) (x i o) - tr V e χ (x i o)) Q := i1.sub (a5 i).1
    have i5 : Integrable (fun o => e ^ 2 * Z + c * wt θ (e ^ 2) (V (x i o))) Q := (integrable_const _).add i3
    refine (integral_mono i2 (i5.add i4) fun o => pt _).trans ?_
    have s1 : ∫ o, ((e ^ 2 * Z + c * wt θ (e ^ 2) (V (x i o))) + (act (k t e) (tr V e χ) (x i o) - tr V e χ (x i o))) ∂Q =
        e ^ 2 * Z + c * ∫ o, wt θ (e ^ 2) (V (x i o)) ∂Q + (∫ o, tr V e χ (x (i + 1) o) ∂Q - ∫ o, tr V e χ (x i o) ∂Q) := by
      rw [integral_add i5 i4, integral_add (integrable_const _) i3, integral_sub i1 (a5 i).1, integral_const,
        probReal_univ, one_smul, integral_const_mul, q1]
    refine (le_of_eq s1).trans ?_
    gcongr; exact (hM.2 i).2
  refine (sum_le_sum fun i _ => v1 (i + 1)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_sub (fun i => ∫ o, tr V e χ (x (i + 1) o) ∂Q) n]
  have b1 := (abs_le.mp (a5 (n + 1)).2).2
  have b2 := (abs_le.mp (a5 (0 + 1)).2).1
  have b3 : (2 * A₅) * M ≤ (2 * A₅ + (C₄ + C₅) + A₆) * M := by gcongr; linarith
  have b4 : A₆ * |t| + (C₄ + C₅) * e ^ j ≤ (2 * A₅ + (C₄ + C₅) + A₆) * (e ^ j + |t|) := by
    have q1 := abs_nonneg t
    have q2 : 0 ≤ e ^ j := by positivity
    have : 0 ≤ (2 * A₅ + A₆) * e ^ j + (2 * A₅ + (C₄ + C₅)) * |t| := by positivity
    linarith
  have b5 : n * (e ^ 2 * Z + c * M) ≤ n * e ^ 2 * Z + n * e ^ 2 * ((2 * A₅ + (C₄ + C₅) + A₆) * (e ^ j + |t|) * M) := by
    calc _ = n * e ^ 2 * Z + n * e ^ 2 * ((A₆ * |t| + (C₄ + C₅) * e ^ j) * M) := by rw [hc']; ring
      _ ≤ _ := by gcongr
  linarith

end RTS.LamKitSum
