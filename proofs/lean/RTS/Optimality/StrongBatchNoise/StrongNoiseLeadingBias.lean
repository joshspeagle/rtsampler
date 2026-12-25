import RTS.Optimality.StrongBatchNoise.StrongNoiseAverages

/-!
# The leading term of the bias with strong noise (paper: `thm:strong-general`)

`mean_lead` is the first-order formula for stationary means: if one step on `φ` is `φ + e² G φ + e³ τ + O(e⁴)` with `h = e ^ 2`, then
the stationary mean of `G φ` is `- e ∫ τ dρ + O(e ^ 2)`. `lead` applies it to the targets of `thm:minibatch`, where `τ` is the third-order
term `StrnExpand.T3` of the batch noise.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnLead

open StepLyap ChainLyap StepExpansion StepBias ChainStep ChainGenerator ChainBounds GrowWeight MinibatchTheorem
  MinibatchInstances BiasFormula TavgSpace StrnCut StrnMean StrnExpand StrnStep StrnSpace
open StepSplitting hiding tr
open CutSharp (BatchP small small_eq noiseP)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : E × E → ℝ} {Γ : Set E} {ρ : Measure (E × E)} {k : ℝ → Kernel (E × E) (E × E)}
  {G : (E × E → ℝ) → E × E → ℝ} {e₀ θ : ℝ} {j : ℕ}

/-- The stationary mean of the increment of a truncated function vanishes. -/
theorem stat_step {P : Kernel (E × E) (E × E)} [IsMarkovKernel P] {μ : Measure (E × E)} [IsProbabilityMeasure μ] (sμ : Stat Γ P μ)
    (V0 : ∀ z, 0 ≤ V z) (mV : Measurable V) (pV : ChainDecay.Inv Γ V) {φ q : E × E → ℝ} (mφ : Measurable φ) (sφ : Slow V φ)
    (iφ : ∀ g ∈ Γ, ∀ z : E × E, φ (z + (g, 0)) = φ z) (mq : Measurable q) (iq : Integrable q μ) {e c M : ℝ} (e0 : 0 < e) (c0 : 0 ≤ c)
    (θ0 : 0 < θ) (iw : Integrable (fun z => wt θ (e ^ 2) (V z)) μ) (lw : ∫ z, wt θ (e ^ 2) (V z) ∂μ ≤ M)
    (h : ∀ z, |act P (tr V e φ) z - (tr V e φ z + e ^ 2 * q z)| ≤ c * wt θ (e ^ 2) (V z)) : e ^ 2 * |∫ z, q z ∂μ| ≤ c * M := by
  have h0 : 0 < e ^ 2 := by positivity
  have mu := tr_meas mV mφ e
  obtain ⟨A, A0, hA⟩ := sφ θ θ0
  have iu : Integrable (tr V e φ) μ := Integrable.of_bound mu.aestronglyMeasurable (A * exp (θ / e ^ 2))
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (tr_bd e0 θ0.le A0 hA z))
  obtain ⟨ia, ea⟩ := stat_integral sμ mu (fun g hg z => by simp only [tr, pV g hg z, iφ g hg z]) iu
  have i1 : Integrable (fun z => act P (tr V e φ) z - tr V e φ z) μ := ia.sub iu
  have mr : Measurable fun z => act P (tr V e φ) z - (tr V e φ z + e ^ 2 * q z) :=
    (GrowBias.act_meas P mu).sub (mu.add (mq.const_mul _))
  obtain ⟨-, lr⟩ := mem1 (Q := μ) (Y := id) (V := V) (θ := θ) (h := e ^ 2) measurable_id mr c0 iw lw h
  have z0 : ∫ z, (act P (tr V e φ) z - (tr V e φ z + e ^ 2 * q z)) ∂μ = -(e ^ 2 * ∫ z, q z ∂μ) := by
    have : (fun z => act P (tr V e φ) z - (tr V e φ z + e ^ 2 * q z)) = fun z => (act P (tr V e φ) z - tr V e φ z) - e ^ 2 * q z := by
      funext z; ring
    rw [this, integral_sub i1 (iq.const_mul _), integral_sub ia iu, ea, integral_const_mul]; ring
  change |∫ z, (act P (tr V e φ) z - (tr V e φ z + e ^ 2 * q z)) ∂μ| ≤ _ at lr
  rwa [z0, abs_neg, abs_mul, abs_of_nonneg h0.le] at lr

/-- **The leading term of the stationary mean.** -/
theorem mean_lead (K : Kit V Γ ρ k G e₀ j) (j1 : 1 ≤ j) {φ τ : E × E → ℝ} (hφ : Test V Γ φ) (tτ : Test V Γ τ)
    (ex : ∀ θ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |act (k e) φ z - (φ z + e ^ 2 * (G φ z + e * τ z))| ≤ A * e ^ (2 + 2) * exp (θ * V z))
    {p : ℕ} {A₀ : ℝ} (A00 : 0 ≤ A₀) (hp : ∀ z, |G φ z| ≤ A₀ * (1 + V z) ^ p) :
    ∃ e₂, 0 < e₂ ∧ e₂ ≤ e₀ ∧ ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat Γ (k e) μ → |∫ z, G φ z ∂μ + e * ∫ z, τ z ∂ρ| ≤ C * e ^ 2 := by
  obtain ⟨θ, θ0, F⟩ := K.drift
  obtain ⟨e₁, e10, e11, c₁, c10, D, D0, dr⟩ := F θ θ0 le_rfl
  have mk := K.markov
  have V0 := K.V0
  have mV := K.cV.measurable
  have mg : Measurable (G φ) := (K.tG φ hφ).1.1.continuous.measurable
  have mτ : Measurable τ := tτ.1.1.continuous.measurable
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ z, τ z ∂ρ := ⟨_, rfl⟩
  obtain ⟨ψ, tψ, hψ⟩ := K.solv τ tτ
  rw [← hc] at hψ ⊢
  obtain ⟨C₁, C10, h₁⟩ := step_gen (j := 2) mV V0 K.e1 le_rfl K.tame (g := fun e z => G φ z + e * τ z)
    hφ.1.1.continuous.measurable hφ.1.slow' ex θ0
  obtain ⟨C₂, C20, h₂⟩ := step mV V0 K.e1 K.hj K.tame tψ.1.1.continuous.measurable tψ.1.slow' (K.ex ψ tψ) θ0
  obtain ⟨e₃, e30, e31, C₃, C30, h₃⟩ := poly V0 θ0 A00 hp
  obtain ⟨e₄, e40, e41, C₄, C40, h₄⟩ := poly (f := fun _ : E × E => c) (p := 0) V0 θ0 (abs_nonneg c) fun z => by simp
  obtain ⟨S₁, S10, s₁⟩ := (K.tG φ hφ).1.slow' (θ / 2) (by positivity)
  obtain ⟨S₂, S20, s₂⟩ := tτ.1.slow' (θ / 2) (by positivity)
  have qD : 0 ≤ D / c₁ := by positivity
  refine ⟨min (min e₀ e₁) (min (min e₃ e₄) (1 / (1 + c₁))), lt_min (lt_min K.e0 e10) (lt_min (lt_min e30 e40) (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), (C₁ + C₂ + C₃ + C₄) * (D / c₁), by positivity, fun e e0 he μ hμ sμ => ?_⟩
  have k0 : e ≤ e₀ := he.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k1 : e ≤ e₁ := he.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : e ≤ e₃ := he.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k4 : e ≤ e₄ := he.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have e1 := k0.trans K.e1
  have h0 : 0 < e ^ 2 := by positivity
  have ch : c₁ * e ^ 2 < 1 := by
    have a := (le_div_iff₀ (by positivity)).mp (he.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have b : e ^ 2 ≤ e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left b c10.le]
  have W0 : ∀ z, 0 ≤ wt θ (e ^ 2) (V z) := fun z => (wt_pos h0 (V0 z)).le
  have mW : Measurable fun z => wt θ (e ^ 2) (V z) := (wt_meas θ _).comp mV
  obtain ⟨iw, lw⟩ := of_lint mW W0 qD (stat_wt K.cV V0 K.pV h0 c10 D0 ch (dr e e0 k1) sμ)
  -- the truncated functions are integrable
  have mc : ∀ {f : E × E → ℝ}, Measurable f → ∀ {A}, 0 ≤ A → (∀ z, |f z| ≤ A * wt θ (e ^ 2) (V z)) →
      Integrable f μ ∧ |∫ z, f z ∂μ| ≤ A * (D / c₁) := fun mf _ A0 hf =>
    mem1 (Q := μ) (Y := id) (V := V) (θ := θ) (h := e ^ 2) measurable_id mf A0 iw lw hf
  have i1 := (mc (tr_meas mV mg e) S10 (tr_le V0 e0 θ0.le S10 s₁)).1
  have i2 := (mc (tr_meas mV mτ e) S20 (tr_le V0 e0 θ0.le S20 s₂)).1
  have i3 := (mc (tr_meas mV (measurable_const (a := c)) e) C40 fun z => (tr_abs e _ z).trans (h₄ e e0 k4 z).1).1
  have t1 : ∀ z, tr V e (fun z => G φ z + e * τ z) z = tr V e (G φ) z + e * tr V e τ z := fun z => by
    unfold tr; split_ifs <;> ring
  have t2 : ∀ z, tr V e (G ψ) z = tr V e τ z - tr V e (fun _ => c) z := fun z => by
    unfold tr; split_ifs; · exact hψ z
    · ring
  -- the two stationary means
  have a1 := stat_step (c := C₁ * e ^ (2 + 2)) (q := fun z => tr V e (G φ) z + e * tr V e τ z) sμ V0 mV K.pV hφ.1.1.continuous.measurable hφ.1.slow' hφ.2
    ((tr_meas mV mg e).add ((tr_meas mV mτ e).const_mul _)) (i1.add (i2.const_mul e)) e0 (by positivity) θ0 iw lw
    fun z => by have := h₁ e e0 k0 z; rwa [t1] at this
  have a2 := stat_step (c := C₂ * e ^ (2 + j)) (q := fun z => tr V e τ z - tr V e (fun _ => c) z) sμ V0 mV K.pV tψ.1.1.continuous.measurable tψ.1.slow' tψ.2
    ((tr_meas mV mτ e).sub (tr_meas mV measurable_const e)) (i2.sub i3) e0 (by positivity) θ0 iw lw
    fun z => by have := h₂ e e0 k0 z; rwa [t2] at this
  obtain ⟨i5, l5⟩ := mc (mg.sub (tr_meas mV mg e)) (by positivity : 0 ≤ C₃ * e ^ 4) fun z => (h₃ e e0 k3 z).2
  obtain ⟨i6, l6⟩ := mc ((measurable_const (a := c)).sub (tr_meas mV measurable_const e)) (by positivity : 0 ≤ C₄ * e ^ 4)
    fun z => (h₄ e e0 k4 z).2
  have b1 : |∫ z, (tr V e (G φ) z + e * tr V e τ z) ∂μ| ≤ C₁ * (D / c₁) * e ^ 2 := by
    refine le_of_mul_le_mul_left (a1.trans (le_of_eq ?_)) h0; ring
  have b2 : |∫ z, (tr V e τ z - tr V e (fun _ => c) z) ∂μ| ≤ C₂ * (D / c₁) * e := by
    refine le_of_mul_le_mul_left (a2.trans ?_) h0
    have : e ^ (2 + j) ≤ e ^ 3 := pow_le_pow_of_le_one e0.le e1 (by omega)
    calc C₂ * e ^ (2 + j) * (D / c₁) ≤ C₂ * e ^ 3 * (D / c₁) := by gcongr
      _ = _ := by ring
  have pw : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
  have b5 : |∫ z, (G φ z - tr V e (G φ) z) ∂μ| ≤ C₃ * (D / c₁) * e ^ 2 := by
    refine l5.trans ?_
    calc _ ≤ C₃ * e ^ 2 * (D / c₁) := by gcongr
      _ = _ := by ring
  have b6 : |∫ z, (c - tr V e (fun _ => c) z) ∂μ| ≤ C₄ * (D / c₁) * e ^ 2 := by
    refine l6.trans ?_
    calc _ ≤ C₄ * e ^ 2 * (D / c₁) := by gcongr
      _ = _ := by ring
  have i7 : Integrable (fun z => G φ z - tr V e (G φ) z) μ := i5
  have i8 : Integrable (fun z => c - tr V e (fun _ => c) z) μ := i6
  have iG : Integrable (G φ) μ := (i7.add i1).congr (.of_forall fun z => by change G φ z - _ + _ = _; ring)
  have eq : ∫ z, G φ z ∂μ + e * c = ∫ z, (G φ z - tr V e (G φ) z) ∂μ + ∫ z, (tr V e (G φ) z + e * tr V e τ z) ∂μ -
      e * ∫ z, (tr V e τ z - tr V e (fun _ => c) z) ∂μ + e * ∫ z, (c - tr V e (fun _ => c) z) ∂μ := by
    rw [integral_sub iG i1, integral_add i1 (i2.const_mul e), integral_sub i2 i3, integral_sub (integrable_const _) i3,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  rw [eq]
  have x1 := abs_add_le (∫ z, (G φ z - tr V e (G φ) z) ∂μ + ∫ z, (tr V e (G φ) z + e * tr V e τ z) ∂μ -
      e * ∫ z, (tr V e τ z - tr V e (fun _ => c) z) ∂μ) (e * ∫ z, (c - tr V e (fun _ => c) z) ∂μ)
  have x2 := abs_sub (∫ z, (G φ z - tr V e (G φ) z) ∂μ + ∫ z, (tr V e (G φ) z + e * tr V e τ z) ∂μ)
    (e * ∫ z, (tr V e τ z - tr V e (fun _ => c) z) ∂μ)
  have x3 := abs_add_le (∫ z, (G φ z - tr V e (G φ) z) ∂μ) (∫ z, (tr V e (G φ) z + e * tr V e τ z) ∂μ)
  rw [abs_mul, abs_of_pos e0] at x1 x2
  have x4 : e * |∫ z, (tr V e τ z - tr V e (fun _ => c) z) ∂μ| ≤ e * (C₂ * (D / c₁) * e) := by gcongr
  have x5 : e * |∫ z, (c - tr V e (fun _ => c) z) ∂μ| ≤ 1 * (C₄ * (D / c₁) * e ^ 2) := by gcongr
  nlinarith

section space

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {r : E → E} {m : Measure E} {U : E → ℝ} {s : E → E}
  {γr c q : ℝ} {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E}
  {M : ℕ → ℝ} {h₀ R : ℝ}

/-- **The leading term of the bias** for the targets of `thm:minibatch` and isotropic batch noise of order `h ^ (-1/2)`, `h = e ^ 2`. -/
theorem lead {N : E × E → ℝ} (N0 : ∀ z, 0 ≤ N z) (G : Good N Γ r m U s (γr + c ^ 2 * q / 2)) (B : BatchP Γ n Sh ν Kh M h₀ R)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (q0 : 0 ≤ q) (g1 : 0 ≤ γr) (c0 : 0 < c) {f : E → ℝ} {p : ℕ} {A : ℝ}
    (hp : ∀ z : E × E, |f z.1| ≤ A * (1 + N z) ^ p) {φ : E × E → ℝ} (t : Test N Γ φ)
    (e : ∀ z, gen s (γr + c ^ 2 * q / 2) φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) :
    ∃ e₂, 0 < e₂ ∧ ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat Γ (Sk s n ν Kh c γr e) μ → Integrable (fun z => f z.1) μ →
      |∫ z, f z.1 ∂μ - ∫ x, f x ∂(m.tilted fun x => -U x) +
        e * ∫ z, T3 s n Sh ν c φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)| ≤ C * e ^ 2 := by
  obtain ⟨g, W, S, a, κ, K, L, C, d, T, hd, q1, q2⟩ := G
  obtain ⟨e₀, ce, P, Z, X⟩ := kit T B iso q0 g1 c0 (.inl rfl)
  have t' := test_swap hd q2 t
  obtain ⟨F0, gr⟩ := grow_swap (f := fun z : E × E => f z.1) N0 X.V0 hd q2 hp (∫ x, f x ∂m.tilted fun x => -U x)
  obtain ⟨e₂, e20, e21, D, D0, H⟩ := mean_lead X le_rfl t' (Z.test₃ φ t') (fun θ θ0 => by
    obtain ⟨A, A0, hA⟩ := Z.rem φ t' θ θ0
    refine ⟨A, A0, fun e e0 he z => ?_⟩
    have := hA e e0 he z
    beta_reduce at this
    have x : φ z + e * 0 + e ^ 2 * gen s (γr + c ^ 2 * q / 2) φ z + e ^ 3 * T3 s n Sh ν c φ z =
      φ z + e ^ 2 * (gen s (γr + c ^ 2 * q / 2) φ z + e * T3 s n Sh ν c φ z) := by ring
    rwa [x] at this) F0 fun z => by rw [e]; exact gr z
  refine ⟨e₂, e20, D, D0, fun t t0 h2 μ hμ sμ i => ?_⟩
  have es : Sk s n ν (small h₀ Kh) c γr t = Sk s n ν Kh c γr t := by
    unfold Sk; rw [small_eq (by positivity) ((by gcongr; exact h2.trans e21 : c * t ≤ c * e₀).trans ce)]
  have := H t t0 h2 μ hμ (es ▸ sμ)
  simp only [e] at this
  rwa [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul] at this

end space

end RTS.StrnLead
