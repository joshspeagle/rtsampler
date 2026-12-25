import RTS.Accuracy.Contraction.MiniBatchConvergence

/-!
# The autocorrelation time of the mini-batch chain (paper: `thm:contraction`(ii))

`acov_sq`: a contraction in mean square bounds every autocovariance of a Lipschitz observable. `iat` sums them. The size of the space
enters through a logarithm only. `ess2` is the statement for the chain of the paper.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateEss

open RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateStationary RateMixing RateLaw RandomStep

section moments

variable {Z : Type*} [MeasurableSpace Z] {a : Measure Z} [IsProbabilityMeasure a]

theorem sq_int {X : Z → ℝ} (hX : MemLp X 2 a) : (∫ x, X x ∂a) ^ 2 ≤ ∫ x, X x ^ 2 ∂a := by
  have h := variance_nonneg X a
  rw [variance_eq_sub hX] at h
  have : ∫ x, (X ^ 2) x ∂a = ∫ x, X x ^ 2 ∂a := rfl
  linarith

theorem memLp_of_lint {X : Z → ℝ} (mX : Measurable X) (h : ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂a ≠ ⊤) : MemLp X 2 a := by
  refine (memLp_two_iff_integrable_sq mX.aestronglyMeasurable).mpr ⟨(mX.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
  exact h.lt_top

/-- Jensen's inequality for the square, without a moment condition. -/
theorem jens {X : Z → ℝ} (mX : Measurable X) : ENNReal.ofReal ((∫ x, X x ∂a) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂a := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂a = ⊤
  · rw [h]; exact le_top
  · have m := memLp_of_lint mX h
    rw [← ofReal_integral_eq_lintegral_ofReal m.integrable_sq (.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sq_int m)

omit [IsProbabilityMeasure a] in
theorem int3 {u v w : Z → ℝ} (hu : Integrable u a) (hv : Integrable v a) (hw : Integrable w a) :
    ∫ x, (u x + v x + w x) ∂a = ∫ x, u x ∂a + ∫ x, v x ∂a + ∫ x, w x ∂a := by
  have e1 : ∫ x, (u x + v x + w x) ∂a = ∫ x, (u x + v x) ∂a + ∫ x, w x ∂a := integral_add (hu.add hv) hw
  have e2 : ∫ x, (u x + v x) ∂a = ∫ x, u x ∂a + ∫ x, v x ∂a := integral_add hu hv
  rw [e1, e2]

/-- The Cauchy–Schwarz inequality for two square integrable functions. -/
theorem cs2 {X Y : Z → ℝ} (hX : MemLp X 2 a) (hY : MemLp Y 2 a) : (∫ x, X x * Y x ∂a) ^ 2 ≤ (∫ x, X x ^ 2 ∂a) * ∫ x, Y x ^ 2 ∂a := by
  have iXY : Integrable (fun x => X x * Y x) a := hX.integrable_mul hY
  have q : ∀ t : ℝ, 0 ≤ (∫ x, X x ^ 2 ∂a) * (t * t) + (2 * ∫ x, X x * Y x ∂a) * t + ∫ x, Y x ^ 2 ∂a := fun t => by
    have e : ∫ x, (t * X x + Y x) ^ 2 ∂a = (∫ x, X x ^ 2 ∂a) * (t * t) + (2 * ∫ x, X x * Y x ∂a) * t + ∫ x, Y x ^ 2 ∂a := by
      have e1 : ∀ x, (t * X x + Y x) ^ 2 = (t * t * X x ^ 2 + 2 * t * (X x * Y x)) + Y x ^ 2 := fun x => by ring
      simp only [e1]
      rw [int3 (hX.integrable_sq.const_mul _) (iXY.const_mul _) hY.integrable_sq, integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun x => sq_nonneg _
  have d := discrim_le_zero q
  unfold discrim at d
  nlinarith

/-- The mean square difference of two independent copies is twice the variance. -/
theorem two_copies {X : Z → ℝ} (hX : MemLp X 2 a) :
    Integrable (fun p : Z × Z => (X p.1 - X p.2) ^ 2) (a.prod a) ∧
      ∫ p, (X p.1 - X p.2) ^ 2 ∂(a.prod a) = 2 * ∫ x, (X x - ∫ w, X w ∂a) ^ 2 ∂a := by
  have i1 : Integrable X a := hX.integrable (by norm_num)
  have j1 : Integrable (fun p : Z × Z => X p.1 ^ 2) (a.prod a) := hX.integrable_sq.comp_fst a
  have j2 : Integrable (fun p : Z × Z => X p.2 ^ 2) (a.prod a) := hX.integrable_sq.comp_snd a
  have j3 : Integrable (fun p : Z × Z => X p.1 * X p.2) (a.prod a) := i1.mul_prod i1
  have e1 : ∀ p : Z × Z, (X p.1 - X p.2) ^ 2 = X p.1 ^ 2 + X p.2 ^ 2 + -2 * (X p.1 * X p.2) := fun p => by ring
  have k1 : ∫ p : Z × Z, X p.1 ^ 2 ∂(a.prod a) = ∫ x, X x ^ 2 ∂a := by
    rw [integral_fun_fst (μ := a) (ν := a) fun x => X x ^ 2]; simp
  have k2 : ∫ p : Z × Z, X p.2 ^ 2 ∂(a.prod a) = ∫ x, X x ^ 2 ∂a := by
    rw [integral_fun_snd (μ := a) (ν := a) fun x => X x ^ 2]; simp
  have k3 : ∫ p : Z × Z, X p.1 * X p.2 ∂(a.prod a) = (∫ x, X x ∂a) * ∫ x, X x ∂a := integral_prod_mul _ _
  simp only [e1]
  refine ⟨(j1.add j2).add (j3.const_mul (-2)), ?_⟩
  rw [int3 j1 j2 (j3.const_mul (-2)), integral_const_mul, k1, k2, k3]
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ w, X w ∂a := ⟨_, rfl⟩
  have e2 : ∀ x, (X x - m) ^ 2 = X x ^ 2 + -2 * m * X x + m ^ 2 := fun x => by ring
  rw [← hm]
  simp only [e2]
  rw [int3 hX.integrable_sq (i1.const_mul _) (integrable_const _), integral_const_mul, ← hm, integral_const, probReal_univ, one_smul]
  ring

end moments

section chain

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}

/-- The mean of `f` after `k` steps. -/
noncomputable def up (P : Kernel Z Z) (f : Z → ℝ) (k : ℕ) (z : Z) : ℝ := ∫ w, f w ∂(P ^ k : Kernel Z Z) z

/-- The autocovariance of `f` at lag `k` for the chain that starts from `a`. -/
noncomputable def acov (P : Kernel Z Z) (a : Measure Z) (f : Z → ℝ) (k : ℕ) : ℝ :=
  ∫ z, (f z - ∫ w, f w ∂a) * (up P f k z - ∫ w, f w ∂a) ∂a

theorem up_meas (P : Kernel Z Z) {f : Z → ℝ} (mf : Measurable f) (k : ℕ) : Measurable (up P f k) :=
  (mf.stronglyMeasurable.integral_kernel (κ := (P ^ k : Kernel Z Z))).measurable

/-- **The autocovariances.** -/
theorem acov_sq (hF : Measurable F) {a : Measure Z} [IsProbabilityMeasure a] (inv : rk μ F ∘ₘ a = a) {g : Z × Z → ℝ} (mg : Measurable g)
    (g0 : ∀ p, 0 ≤ g p) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (hG : ∀ p, ∫⁻ q, ENNReal.ofReal (g q) ∂rk μ (twin F) p ≤ ENNReal.ofReal ρ * ENNReal.ofReal (g p))
    {f : Z → ℝ} (mf : Measurable f) (f2 : MemLp f 2 a) {l J : ℝ} (hf : ∀ p : Z × Z, (f p.1 - f p.2) ^ 2 ≤ l * g p) (l0 : 0 ≤ l) (J0 : 0 ≤ J)
    (hJ : ∫⁻ p, ENNReal.ofReal (g p) ∂(a.prod a) ≤ ENNReal.ofReal J) (k : ℕ) :
    acov (rk μ F) a f k ^ 2 ≤ (∫ z, (f z - ∫ w, f w ∂a) ^ 2 ∂a) * min (∫ z, (f z - ∫ w, f w ∂a) ^ 2 ∂a) (l * ρ ^ k * J / 2) := by
  have mk : IsMarkovKernel (rk μ F) := rk_markov hF
  have mk' : IsMarkovKernel (rk μ (twin F)) := rk_markov (twin_meas hF)
  have mkn := pow_markov (rk μ F) k
  have mkn' := pow_markov (rk μ (twin F)) k
  have invk := inv_pow inv k
  have mu := up_meas (rk μ F) mf k
  have f1 : Integrable f a := f2.integrable (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ w, f w ∂a := ⟨_, rfl⟩
  have fm : MemLp (fun z => f z - m) 2 a := f2.sub (memLp_const m)
  -- almost every start gives a square integrable `f`
  have fin : ∫⁻ z, ∫⁻ w, ENNReal.ofReal ((f w - m) ^ 2) ∂(rk μ F ^ k : Kernel Z Z) z ∂a = ∫⁻ z, ENNReal.ofReal ((f z - m) ^ 2) ∂a := by
    rw [← lint_comp _ _ ((mf.sub_const m).pow_const 2).ennreal_ofReal, invk]
  have fin2 : ∫⁻ z, ENNReal.ofReal ((f z - m) ^ 2) ∂a = ENNReal.ofReal (∫ z, (f z - m) ^ 2 ∂a) :=
    (ofReal_integral_eq_lintegral_ofReal fm.integrable_sq (.of_forall fun x => sq_nonneg _)).symm
  have ae : ∀ᵐ z ∂a, MemLp (fun w => f w - m) 2 ((rk μ F ^ k : Kernel Z Z) z) := by
    have : ∀ᵐ z ∂a, ∫⁻ w, ENNReal.ofReal ((f w - m) ^ 2) ∂(rk μ F ^ k : Kernel Z Z) z < ⊤ :=
      ae_lt_top ((mf.sub_const m).pow_const 2).ennreal_ofReal.lintegral_kernel (by rw [fin, fin2]; exact ENNReal.ofReal_ne_top)
    filter_upwards [this] with z hz
    exact memLp_of_lint (mf.sub_const m) hz.ne
  have aei : ∀ᵐ z ∂a, Integrable f ((rk μ F ^ k : Kernel Z Z) z) := by
    filter_upwards [ae] with z hz
    have := (hz.integrable (by norm_num)).add (integrable_const m)
    refine this.congr (.of_forall fun w => ?_)
    simp
  have um : ∀ᵐ z ∂a, up (rk μ F) f k z - m = ∫ w, (f w - m) ∂(rk μ F ^ k : Kernel Z Z) z := by
    filter_upwards [aei] with z hz
    rw [integral_sub hz (integrable_const m), integral_const, probReal_univ, one_smul, up]
  -- the first bound of the second moment
  have b1 : ∫⁻ z, ENNReal.ofReal ((up (rk μ F) f k z - m) ^ 2) ∂a ≤ ENNReal.ofReal (∫ z, (f z - m) ^ 2 ∂a) := by
    rw [← fin2, ← fin]
    refine lintegral_mono_ae ?_
    filter_upwards [um] with z hz
    rw [hz]; exact jens (mf.sub_const m)
  have uL : MemLp (fun z => up (rk μ F) f k z - m) 2 a := memLp_of_lint (mu.sub_const m) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b1)
  have v0 : 0 ≤ ∫ z, (f z - m) ^ 2 ∂a := integral_nonneg fun x => sq_nonneg _
  have c1 : ∫ z, (up (rk μ F) f k z - m) ^ 2 ∂a ≤ ∫ z, (f z - m) ^ 2 ∂a := by
    rw [← ENNReal.ofReal_le_ofReal_iff v0]
    exact (ofReal_integral_eq_lintegral_ofReal uL.integrable_sq (.of_forall fun x => sq_nonneg _)).trans_le b1
  -- the second bound uses the coupling
  have uL' : MemLp (up (rk μ F) f k) 2 a := by
    have := uL.add (memLp_const m)
    refine this.ae_eq (.of_forall fun z => ?_)
    simp
  have mean : ∫ z, up (rk μ F) f k z ∂a = m := by
    have := int_comp (rk μ F ^ k : Kernel Z Z) a (f := f) (by rw [invk]; exact f1)
    rw [invk] at this
    rw [hm, this]; rfl
  have b2 : ∫⁻ p, ENNReal.ofReal ((up (rk μ F) f k p.1 - up (rk μ F) f k p.2) ^ 2) ∂(a.prod a) ≤ ENNReal.ofReal (l * ρ ^ k * J) := by
    have pt : ∀ᵐ p ∂(a.prod a), ENNReal.ofReal ((up (rk μ F) f k p.1 - up (rk μ F) f k p.2) ^ 2) ≤
        ENNReal.ofReal (l * ρ ^ k) * ENNReal.ofReal (g p) := by
      have h1 : ∀ᵐ p ∂(a.prod a), Integrable f ((rk μ F ^ k : Kernel Z Z) p.1) := Measure.quasiMeasurePreserving_fst.ae aei
      have h2 : ∀ᵐ p ∂(a.prod a), Integrable f ((rk μ F ^ k : Kernel Z Z) p.2) := Measure.quasiMeasurePreserving_snd.ae aei
      filter_upwards [h1, h2] with p i1 i2
      obtain ⟨T, hT⟩ : ∃ T, T = (rk μ (twin F) ^ k : Kernel (Z × Z) (Z × Z)) p := ⟨_, rfl⟩
      have t1 : T.map Prod.fst = (rk μ F ^ k : Kernel Z Z) p.1 := Measure.ext_of_lintegral _ fun φ mφ => by
        rw [lintegral_map mφ measurable_fst, hT, marg_fst hF mφ]
      have t2 : T.map Prod.snd = (rk μ F ^ k : Kernel Z Z) p.2 := Measure.ext_of_lintegral _ fun φ mφ => by
        rw [lintegral_map mφ measurable_snd, hT, marg_snd hF mφ]
      have pT : IsProbabilityMeasure T := by rw [hT]; infer_instance
      have j1 : Integrable (fun q : Z × Z => f q.1) T := by rw [← t1] at i1; exact i1.comp_measurable measurable_fst
      have j2 : Integrable (fun q : Z × Z => f q.2) T := by rw [← t2] at i2; exact i2.comp_measurable measurable_snd
      have e : up (rk μ F) f k p.1 - up (rk μ F) f k p.2 = ∫ q, (f q.1 - f q.2) ∂T := by
        rw [integral_sub j1 j2, up, up, ← t1, ← t2, integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable,
          integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
      rw [e]
      refine (jens ((mf.comp measurable_fst).sub (mf.comp measurable_snd))).trans ?_
      calc ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂T ≤ ∫⁻ q, ENNReal.ofReal l * ENNReal.ofReal (g q) ∂T :=
            lintegral_mono fun q => by rw [← ENNReal.ofReal_mul l0]; exact ENNReal.ofReal_le_ofReal (hf q)
        _ = ENNReal.ofReal l * ∫⁻ q, ENNReal.ofReal (g q) ∂T := lintegral_const_mul _ mg.ennreal_ofReal
        _ ≤ ENNReal.ofReal l * (ENNReal.ofReal ρ ^ k * ENNReal.ofReal (g p)) := by
            rw [hT]; gcongr; exact cost_pow mg.ennreal_ofReal hG k p
        _ = _ := by rw [ENNReal.ofReal_mul l0, ENNReal.ofReal_pow ρ0, mul_assoc]
    refine (lintegral_mono_ae pt).trans ?_
    have e3 : ENNReal.ofReal (l * ρ ^ k * J) = ENNReal.ofReal (l * ρ ^ k) * ENNReal.ofReal J := ENNReal.ofReal_mul (by positivity)
    rw [lintegral_const_mul _ mg.ennreal_ofReal, e3]
    gcongr
  have c2 : ∫ z, (up (rk μ F) f k z - m) ^ 2 ∂a ≤ l * ρ ^ k * J / 2 := by
    obtain ⟨i, e⟩ := two_copies uL'
    rw [mean] at e
    have : ∫ p, (up (rk μ F) f k p.1 - up (rk μ F) f k p.2) ^ 2 ∂(a.prod a) ≤ l * ρ ^ k * J := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
      exact (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => sq_nonneg _)).trans_le b2
    linarith
  have fin3 := cs2 fm uL
  rw [acov, ← hm]
  exact fin3.trans (mul_le_mul_of_nonneg_left (le_min c1 c2) v0)

end chain

section sum

/-- **The sum of the autocorrelations.** The logarithm is the time that a chain needs to forget the scale of the start. -/
theorem iat {A : ℕ → ℝ} {v lm S : ℝ} (v0 : 0 < v) (l0 : 0 < lm) (l1 : lm < 1)
    (h : ∀ k, A k ^ 2 ≤ v * min v (v * (S * (1 - lm) ^ k))) (N : ℕ) :
    1 + 2 * ∑ k ∈ range N, |A (k + 1)| / v ≤ 3 + 4 / lm + 2 / lm * max 0 (log S) := by
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - lm) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q2 : q ^ 2 = 1 - lm := by rw [hq, Real.sq_sqrt (by linarith)]
  have q1 : q < 1 := by nlinarith
  obtain ⟨k₀, hk⟩ : ∃ k₀ : ℕ, k₀ = ⌈max 0 (log S) / lm⌉₊ := ⟨_, rfl⟩
  have m0 : 0 ≤ max 0 (log S) := le_max_left _ _
  have k1 : max 0 (log S) / lm ≤ k₀ := by rw [hk]; exact Nat.le_ceil _
  have k2 : (k₀ : ℝ) ≤ max 0 (log S) / lm + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have sk : S * (1 - lm) ^ k₀ ≤ 1 := by
    rcases le_or_gt S 0 with s | s
    · have : 0 ≤ (1 - lm) ^ k₀ := pow_nonneg (by linarith) _
      nlinarith
    · have e1 : (1 - lm) ^ k₀ ≤ exp (-(lm * k₀)) := by
        calc (1 - lm) ^ k₀ ≤ exp (-lm) ^ k₀ := by
              have := add_one_le_exp (-lm)
              exact pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = _ := by rw [← exp_nat_mul]; congr 1; ring
      have e2 : log S ≤ lm * k₀ := by
        rw [div_le_iff₀ l0] at k1
        linarith [le_max_right 0 (log S)]
      calc S * (1 - lm) ^ k₀ ≤ S * exp (-(lm * k₀)) := by gcongr
        _ = exp (log S) * exp (-(lm * k₀)) := by rw [exp_log s]
        _ = exp (log S - lm * k₀) := by rw [← exp_add]; congr 1
        _ ≤ 1 := by rw [exp_le_one_iff]; linarith
  have b1 : ∀ k, |A k| / v ≤ 1 := fun k => by
    rw [div_le_one v0]
    refine abs_le_of_sq_le_sq ((h k).trans ?_) v0.le
    calc v * min v (v * (S * (1 - lm) ^ k)) ≤ v * v := by gcongr; exact min_le_left _ _
      _ = v ^ 2 := by ring
  have b2 : ∀ j, |A (k₀ + j)| / v ≤ q ^ j := fun j => by
    rw [div_le_iff₀ v0]
    refine abs_le_of_sq_le_sq ((h _).trans ?_) (by positivity)
    calc v * min v (v * (S * (1 - lm) ^ (k₀ + j))) ≤ v * (v * (S * (1 - lm) ^ (k₀ + j))) := by gcongr; exact min_le_right _ _
      _ = v ^ 2 * (S * (1 - lm) ^ k₀) * (1 - lm) ^ j := by rw [pow_add]; ring
      _ ≤ v ^ 2 * 1 * (1 - lm) ^ j := by
          have : 0 ≤ (1 - lm) ^ j := pow_nonneg (by linarith) _
          gcongr
      _ = (q ^ j * v) ^ 2 := by rw [← q2]; ring
  have geo : ∀ J : ℕ, ∑ x ∈ range J, q ^ (x + 1) ≤ 2 / lm := fun J => by
    have e : (∑ x ∈ range J, q ^ (x + 1)) * (1 - q) = q - q ^ (J + 1) := by
      induction J with
      | zero => simp
      | succ J ih => rw [sum_range_succ, add_mul, ih]; ring
    have p : 0 ≤ q ^ (J + 1) := pow_nonneg q0 _
    have q3 : 0 < 1 - q := by linarith
    have : ∑ x ∈ range J, q ^ (x + 1) ≤ q / (1 - q) := by rw [le_div_iff₀ q3, e]; linarith
    refine this.trans ?_
    rw [div_le_div_iff₀ q3 l0]
    nlinarith
  have tot : ∑ k ∈ range N, |A (k + 1)| / v ≤ k₀ + 2 / lm := by
    rcases le_total N k₀ with c | c
    · have : ∑ k ∈ range N, |A (k + 1)| / v ≤ ∑ _k ∈ range N, (1 : ℝ) := sum_le_sum fun k _ => b1 _
      rw [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      have c' : (N : ℝ) ≤ k₀ := by exact_mod_cast c
      have : 0 < 2 / lm := by positivity
      linarith
    · obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [sum_range_add]
      have s1 : ∑ k ∈ range k₀, |A (k + 1)| / v ≤ ∑ _k ∈ range k₀, (1 : ℝ) := sum_le_sum fun k _ => b1 _
      rw [sum_const, card_range, nsmul_eq_mul, mul_one] at s1
      have s2 : ∑ x ∈ range J, |A (k₀ + x + 1)| / v ≤ ∑ x ∈ range J, q ^ (x + 1) := sum_le_sum fun x _ => b2 (x + 1)
      linarith [geo J]
  have e3 : 4 / lm = 2 * (2 / lm) := by ring
  have e4 : 2 / lm * max 0 (log S) = 2 * (max 0 (log S) / lm) := by ring
  linarith

end sum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [Nonempty ι] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ} {c σ h κ₀ κ₁ m M χ η ℓ : ℝ} {n : β → E → E} {K : β → E → E →L[ℝ] E} {s : E → E}
  {ν : Measure β} [IsProbabilityMeasure ν] {x₀ : E} {V₀ : ℝ}

/-- **The autocorrelation time** of an observable that is Lipschitz in the twisted distance, when the damping does not depend on the
position. The dimension enters through the constant `CV` inside the logarithm. -/
theorem ess2 (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (N : Dmp (fun b => ν.real {b}) e κ n K χ 0 ℓ) (T : Tgt s m M)
    (H : Cond c (h * (1 + c) / 2) h κ₁ m M χ ℓ) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b))
    (hV : ∑ b, ν.real {b} * ‖n b x₀‖ ^ 2 ≤ V₀) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μs = μs)
    (mom : ∫⁻ w, ENNReal.ofReal (Vr e κ c h κ₁ x₀ w) ∂μs ≤
      ENNReal.ofReal (CV c σ h κ₁ V₀ (Module.finrank ℝ E) / lam c (h * (1 + c) / 2) h κ₀ m))
    {f : E × E → ℝ} (mf : Measurable f) {l : ℝ} (l0 : 0 ≤ l) (hf : ∀ p : (E × E) × (E × E), (f p.1 - f p.2) ^ 2 ≤ l * NZ e κ c h κ₁ p)
    {v : ℝ} (hv : v = ∫ z, (f z - ∫ w, f w ∂μs) ^ 2 ∂μs) (v0 : 0 < v) (k : ℕ) :
    1 + 2 * ∑ j ∈ range k, |acov (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) μs f (j + 1)| / v ≤
      3 + 4 / lam c (h * (1 + c) / 2) h κ₀ m + 2 / lam c (h * (1 + c) / 2) h κ₀ m *
        max 0 (log (2 * l * (CV c σ h κ₁ V₀ (Module.finrank ℝ E) / lam c (h * (1 + c) / 2) h κ₀ m) / v)) := by
  obtain ⟨l1, l2⟩ := lam_mem P H T.m0 T.mM
  have V00 : 0 ≤ V₀ := le_trans (sum_nonneg fun b _ => by positivity) hV
  have C0 := CV_nonneg (σ := σ) P V00 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  have mF : Measurable (Fs s n K h c σ) := Fs_meas T.cont cn cK
  have G2 := contr2 (σ := σ) P N T H cn cK
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam c (h * (1 + c) / 2) h κ₀ m := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = CV c σ h κ₁ V₀ (Module.finrank ℝ E) / lam c (h * (1 + c) / 2) h κ₀ m := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  rw [← hB] at mom ⊢
  rw [← hΛ] at l1 l2 G2 ⊢
  -- the mean cost of two independent copies
  have hJ : ∫⁻ p, ENNReal.ofReal (NZ e κ c h κ₁ p) ∂(μs.prod μs) ≤ ENNReal.ofReal (4 * B) := by
    have m1 : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (NZ e κ c h κ₁ p) := NZ_cont.measurable.ennreal_ofReal
    have mV : Measurable (Vr e κ c h κ₁ x₀) := Vr_cont.measurable
    rw [lintegral_prod_symm _ m1.aemeasurable]
    refine (lintegral_mono fun z => cost_at P B0 mom z).trans ?_
    have k1 : ∀ z, ENNReal.ofReal (2 * B + 2 * Vr e κ c h κ₁ x₀ z) = ENNReal.ofReal (2 * B) + 2 * ENNReal.ofReal (Vr e κ c h κ₁ x₀ z) := fun z => by
      have := Vr_nonneg (e := e) (x₀ := x₀) P z
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := Vr e κ c h κ₁ x₀ z) zero_le_two]; simp
    simp only [k1]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ mV.ennreal_ofReal]
    calc _ ≤ ENNReal.ofReal (2 * B) + 2 * ENNReal.ofReal B := by gcongr
      _ = _ := by
        have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [this, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have f2 : MemLp f 2 μs := by
    by_contra bad
    have : v = 0 := by
      rw [hv]
      refine integral_undef fun i => bad ?_
      have := ((memLp_two_iff_integrable_sq (mf.sub_const _).aestronglyMeasurable).mpr i).add (memLp_const (∫ w, f w ∂μs))
      refine this.ae_eq (.of_forall fun z => ?_)
      simp
    linarith
  refine iat (A := fun k => acov (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) μs f k) (S := 2 * l * B / v) v0 l1 (by linarith) (fun j => ?_) k
  have := acov_sq mF inv NZ_cont.measurable (NZ_nonneg P) (ρ := 1 - Λ) (by linarith) G2 mf f2 hf l0 (by positivity) hJ j
  rw [← hv] at this
  refine this.trans (le_of_eq ?_)
  congr 2
  field_simp; ring

end RTS.RateEss
