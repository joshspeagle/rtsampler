import RTS.Directional.NoiseLimit.NoiseLimitCost
import RTS.Directional.Midpoint.NoiseAsRefresh
import RTS.Cost.CostLaw.ControlVariateCost

/-!
# The cost of an average when the noise depends on the state (paper: `thm:control`(v))

On a Gaussian target the kick has the noise `C(y) ξ` with a covariance `Z(y)` that may depend on the midpoint `y` in any
measurable way, and the damping is `P(y) = (1 + Z(y) / 4)⁻¹`. In the variables `r = v - (h/2) H (y - m)` before the kick and
`r⁺ = v' + (h/2) H (y - m)` after the kick, the pair `(r, r⁺)` is exchangeable given `y` (`swap`). With `a = h⁻¹ H⁻¹ w`, the sum
of the centered midpoints along `w` is the difference of a martingale and a martingale in reversed time, plus two end terms.
Both martingales have the variance `K V / 4`, where `V` is the mean of `⟪Z(y) H⁻¹ w, H⁻¹ w⟫ / h²` over the midpoints. So the
second moment of the sum is at most `(√(K V) + 2 √⟪W a, a⟫)²` (`cost`). -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostState

open GaussOp (IsN isN_std ext_pair prod_cf)
open MidpointLaw (Damp split)
open NoiseLimit (gm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Martingales in both directions of time -/

section both

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- The law of the state and of the running sum of `f`. -/
noncomputable def law (st : S × Ω → S) (ρ : Measure Ω) (f : S → ℝ) (τ : Measure S) : ℕ → Measure (S × ℝ)
  | 0 => τ.map fun s => (s, 0)
  | k + 1 => ((law st ρ f τ k).prod ρ).map fun q => (st (q.1.1, q.2), q.1.2 + f q.1.1)

/-- The same with the running sum of `M'`. -/
noncomputable def law2 (st : S × Ω → S) (ρ : Measure Ω) (f : S → ℝ) (M' : S × Ω → ℝ) (τ : Measure S) : ℕ → Measure (S × ℝ × ℝ)
  | 0 => τ.map fun s => (s, 0, 0)
  | k + 1 => ((law2 st ρ f M' τ k).prod ρ).map fun q => (st (q.1.1, q.2), q.1.2.1 + f q.1.1, q.1.2.2 + M' (q.1.1, q.2))

/-- A stationary chain `s' = st (s, ω)` whose observable is `f s = g s - g s' + M - M'`, where `M` has mean zero given the old
state and `M'` has mean zero given the new state. -/
structure Both (τ : Measure S) (ρ : Measure Ω) (st : S × Ω → S) (f g : S → ℝ) (M M' : S × Ω → ℝ) : Prop where
  ms : Measurable st
  inv : (τ.prod ρ).map st = τ
  mf : Measurable f
  mg : Measurable g
  mM : Measurable M
  mM' : Measurable M'
  Lg : MemLp g 2 τ
  LM : MemLp M 2 (τ.prod ρ)
  LM' : MemLp M' 2 (τ.prod ρ)
  dec : ∀ s ω, f s = g s - g (st (s, ω)) + M (s, ω) - M' (s, ω)
  fwd : ∀ s, ∫ ω, M (s, ω) ∂ρ = 0
  bwd : ∀ φ : S → ℝ, Measurable φ → MemLp φ 2 τ → ∫ q, M' q * φ (st q) ∂τ.prod ρ = 0

theorem sq_add {Ω' : Type*} [MeasurableSpace Ω'] {N : Measure Ω'} {f g : Ω' → ℝ} (hf : MemLp f 2 N) (hg : MemLp g 2 N)
    (h0 : ∫ x, f x * g x ∂N = 0) :
    ∫ x, (f x + g x) ^ 2 ∂N = ∫ x, f x ^ 2 ∂N + ∫ x, g x ^ 2 ∂N := by
  have fg : Integrable (fun x => 2 * (f x * g x)) N := (hf.integrable_mul hg).const_mul 2
  have e : ∀ x, (f x + g x) ^ 2 = f x ^ 2 + g x ^ 2 + 2 * (f x * g x) := fun x => by ring
  have i : Integrable (fun x => f x ^ 2 + g x ^ 2) N := hf.integrable_sq.add hg.integrable_sq
  simp only [e]
  rw [integral_add i fg, integral_add hf.integrable_sq hg.integrable_sq, integral_const_mul, h0, mul_zero, add_zero]

/-- Triangle inequality for second moments. -/
theorem tri {Ω' : Type*} [MeasurableSpace Ω'] {N : Measure Ω'} {f g : Ω' → ℝ} (hf : MemLp f 2 N) (hg : MemLp g 2 N) :
    √(∫ x, (f x + g x) ^ 2 ∂N) ≤ √(∫ x, f x ^ 2 ∂N) + √(∫ x, g x ^ 2 ∂N) := by
  have a := (abs_le.mp (NoiseCost.l2 hf hg)).2
  have f0 : 0 ≤ ∫ x, f x ^ 2 ∂N := integral_nonneg fun x => sq_nonneg _
  have g0 : 0 ≤ ∫ x, g x ^ 2 ∂N := integral_nonneg fun x => sq_nonneg _
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt f0, sq_sqrt g0]; linarith

variable {τ : Measure S} {ρ : Measure Ω} {st : S × Ω → S} {f g : S → ℝ} {M M' : S × Ω → ℝ} [IsProbabilityMeasure τ]
    [IsProbabilityMeasure ρ]

/-- What holds after `k` steps: the state is stationary, the sum of the reversed increments is uncorrelated with every function
of the present state, and both sums have the second moments of sums of uncorrelated terms. -/
structure Inv (τ : Measure S) (ρ : Measure Ω) (g : S → ℝ) (M M' : S × Ω → ℝ) (k : ℕ) (Y : Measure (S × ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure Y
  st : Y.map Prod.fst = τ
  Lb : MemLp (fun x => x.2.2) 2 Y
  LF : MemLp (fun x => x.2.1 + g x.1 + x.2.2) 2 Y
  orth : ∀ φ : S → ℝ, Measurable φ → MemLp φ 2 τ → ∫ x, x.2.2 * φ x.1 ∂Y = 0
  vb : ∫ x, x.2.2 ^ 2 ∂Y = k * ∫ q, M' q ^ 2 ∂τ.prod ρ
  vF : ∫ x, (x.2.1 + g x.1 + x.2.2) ^ 2 ∂Y = ∫ s, g s ^ 2 ∂τ + k * ∫ q, M q ^ 2 ∂τ.prod ρ

theorem Both.zero (A : Both τ ρ st f g M M') : Inv τ ρ g M M' 0 (law2 st ρ f M' τ 0) := by
  have m0 : Measurable fun s : S => ((s, 0, 0) : S × ℝ × ℝ) := by fun_prop
  have mg := A.mg
  have mF : Measurable fun x : S × ℝ × ℝ => x.2.1 + g x.1 + x.2.2 := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff m0.aemeasurable).mpr inferInstance, ?_, ?_, ?_, fun φ mφ hφ => ?_, ?_, ?_⟩
  · rw [law2, Measure.map_map measurable_fst m0]; exact Measure.map_id
  · refine (memLp_map_measure_iff (by fun_prop) m0.aemeasurable).mpr ?_
    exact (memLp_const (0 : ℝ))
  · refine (memLp_map_measure_iff mF.aestronglyMeasurable m0.aemeasurable).mpr ?_
    refine A.Lg.ae_eq (Eventually.of_forall fun s => ?_)
    simp
  · rw [law2, integral_map m0.aemeasurable (by fun_prop)]; simp
  · rw [law2, integral_map m0.aemeasurable (by fun_prop)]; simp
  · rw [law2, integral_map m0.aemeasurable (mF.pow_const 2).aestronglyMeasurable]; simp

theorem Both.succ (A : Both τ ρ st f g M M') {k : ℕ} (I : Inv τ ρ g M M' k (law2 st ρ f M' τ k)) : Inv τ ρ g M M' (k + 1)
    (law2 st ρ f M' τ (k + 1)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = law2 st ρ f M' τ k := ⟨_, rfl⟩
  rw [law2]
  rw [← hY] at I ⊢
  have := I.prob
  have ms := A.ms; have mf := A.mf; have mg := A.mg; have mM := A.mM; have mM' := A.mM'
  have mp : Measurable fun q : (S × ℝ × ℝ) × Ω => (q.1.1, q.2) := by fun_prop
  have mG : Measurable fun q : (S × ℝ × ℝ) × Ω => (st (q.1.1, q.2), q.1.2.1 + f q.1.1, q.1.2.2 + M' (q.1.1, q.2)) := by fun_prop
  have hp : (Y.prod ρ).map (fun q => (q.1.1, q.2)) = τ.prod ρ := by
    have := Measure.map_prod_map Y ρ (f := Prod.fst) (g := id) measurable_fst measurable_id
    rw [I.st, Measure.map_id] at this
    exact this.symm
  -- transport of functions of the state and the innovation
  have Lp : ∀ {ψ : S × Ω → ℝ}, Measurable ψ → MemLp ψ 2 (τ.prod ρ) → MemLp (fun q : (S × ℝ × ℝ) × Ω =>
      ψ (q.1.1, q.2)) 2 (Y.prod ρ) := fun {ψ} mψ hψ => by
    rw [← hp] at hψ
    exact (memLp_map_measure_iff mψ.aestronglyMeasurable mp.aemeasurable).mp hψ
  have ip : ∀ {ψ : S × Ω → ℝ}, Measurable ψ → ∫ q, ψ (q.1.1, q.2) ∂Y.prod ρ = ∫ q, ψ q ∂τ.prod ρ := fun {ψ} mψ => by
    rw [← hp, integral_map mp.aemeasurable mψ.aestronglyMeasurable]
  have Lb : MemLp (fun q : (S × ℝ × ℝ) × Ω => q.1.2.2) 2 (Y.prod ρ) := I.Lb.comp_fst ρ
  have LF : MemLp (fun q : (S × ℝ × ℝ) × Ω => q.1.2.1 + g q.1.1 + q.1.2.2) 2 (Y.prod ρ) := I.LF.comp_fst ρ
  have LM := Lp mM A.LM
  have LM' := Lp mM' A.LM'
  -- the old sum is uncorrelated with functions of the old state and the innovation
  have or : ∀ {ψ : S × Ω → ℝ}, Measurable ψ → MemLp ψ 2 (τ.prod ρ) → ∫ q : (S × ℝ × ℝ) × Ω, q.1.2.2 * ψ (q.1.1, q.2) ∂Y.prod ρ =
      0 := fun {ψ} mψ hψ => by
    rw [integral_prod_symm (fun q : (S × ℝ × ℝ) × Ω => q.1.2.2 * ψ (q.1.1, q.2)) (Lb.integrable_mul (Lp mψ hψ))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hψ.integrable_sq.prod_left_ae] with ω hω
    have mω : Measurable fun s => ψ (s, ω) := by fun_prop
    exact I.orth (fun s => ψ (s, ω)) mω ((memLp_two_iff_integrable_sq mω.aestronglyMeasurable).mpr hω)
  have mF : Measurable fun x : S × ℝ × ℝ => x.2.1 + g x.1 + x.2.2 := by fun_prop
  have eF : ∀ q : (S × ℝ × ℝ) × Ω, (q.1.2.1 + f q.1.1) + g (st (q.1.1, q.2)) + (q.1.2.2 + M' (q.1.1, q.2)) =
      (q.1.2.1 + g q.1.1 + q.1.2.2) + M (q.1.1, q.2) := fun q => by rw [A.dec q.1.1 q.2]; ring
  refine ⟨(Measure.isProbabilityMeasure_map_iff mG.aemeasurable).mpr inferInstance, ?_, ?_, ?_, fun φ mφ hφ => ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mG]
    change (Y.prod ρ).map (st ∘ fun q => (q.1.1, q.2)) = τ
    rw [← Measure.map_map ms mp, hp, A.inv]
  · refine (memLp_map_measure_iff (by fun_prop) mG.aemeasurable).mpr ?_
    exact Lb.add LM'
  · refine (memLp_map_measure_iff mF.aestronglyMeasurable mG.aemeasurable).mpr ?_
    exact (LF.add LM).ae_eq (Eventually.of_forall fun q => (eF q).symm)
  · rw [integral_map mG.aemeasurable (by fun_prop)]
    have hφ' : MemLp (fun q => φ (st q)) 2 (τ.prod ρ) := by
      rw [← A.inv] at hφ
      exact (memLp_map_measure_iff mφ.aestronglyMeasurable ms.aemeasurable).mp hφ
    have mψ : Measurable fun q => φ (st q) := mφ.comp ms
    have a1 := or mψ hφ'
    have a2 : ∫ q : (S × ℝ × ℝ) × Ω, M' (q.1.1, q.2) * φ (st (q.1.1, q.2)) ∂Y.prod ρ = 0 := by
      rw [ip (ψ := fun q => M' q * φ (st q)) (mM'.mul mψ), A.bwd φ mφ hφ]
    have i1 : Integrable (fun q : (S × ℝ × ℝ) × Ω => q.1.2.2 * φ (st (q.1.1, q.2))) (Y.prod ρ) := Lb.integrable_mul (Lp mψ hφ')
    have i2 : Integrable (fun q : (S × ℝ × ℝ) × Ω => M' (q.1.1, q.2) * φ (st (q.1.1, q.2))) (Y.prod ρ) :=
        LM'.integrable_mul (Lp mψ hφ')
    simp only [add_mul]
    rw [integral_add i1 i2, a1, a2, add_zero]
  · rw [integral_map mG.aemeasurable (by fun_prop)]
    have a := sq_add Lb LM' (or mM' A.LM')
    have b : ∫ q : (S × ℝ × ℝ) × Ω, q.1.2.2 ^ 2 ∂Y.prod ρ = ∫ x, x.2.2 ^ 2 ∂Y := by
      rw [integral_fun_fst (fun x : S × ℝ × ℝ => x.2.2 ^ 2)]; simp
    change ∫ q : (S × ℝ × ℝ) × Ω, (q.1.2.2 + M' (q.1.1, q.2)) ^ 2 ∂Y.prod ρ = _
    rw [a, b, I.vb, ip (ψ := fun q => M' q ^ 2) (mM'.pow_const 2)]; push_cast; ring
  · rw [integral_map mG.aemeasurable (mF.pow_const 2).aestronglyMeasurable]
    have o : ∫ q : (S × ℝ × ℝ) × Ω, (q.1.2.1 + g q.1.1 + q.1.2.2) * M (q.1.1, q.2) ∂Y.prod ρ = 0 := by
      rw [integral_prod (fun q : (S × ℝ × ℝ) × Ω => (q.1.2.1 + g q.1.1 + q.1.2.2) * M (q.1.1, q.2)) (LF.integrable_mul LM)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      change ∫ ω, (x.2.1 + g x.1 + x.2.2) * M (x.1, ω) ∂ρ = 0
      rw [integral_const_mul, A.fwd, mul_zero]
    have a := sq_add LF LM o
    have b : ∫ q : (S × ℝ × ℝ) × Ω, (q.1.2.1 + g q.1.1 + q.1.2.2) ^ 2 ∂Y.prod ρ = ∫ x, (x.2.1 + g x.1 + x.2.2) ^ 2 ∂Y := by
      rw [integral_fun_fst (fun x : S × ℝ × ℝ => (x.2.1 + g x.1 + x.2.2) ^ 2)]; simp
    change ∫ q : (S × ℝ × ℝ) × Ω, ((q.1.2.1 + f q.1.1) + g (st (q.1.1, q.2)) + (q.1.2.2 + M' (q.1.1, q.2))) ^ 2 ∂Y.prod ρ = _
    simp only [eF]
    rw [a, b, I.vF, ip (ψ := fun q => M q ^ 2) (mM.pow_const 2)]; push_cast; ring

theorem Both.all (A : Both τ ρ st f g M M') (k : ℕ) : Inv τ ρ g M M' k (law2 st ρ f M' τ k) := by
  induction k with
  | zero => exact A.zero
  | succ k ih => exact A.succ ih

theorem Both.law_eq (A : Both τ ρ st f g M M') (k : ℕ) : law st ρ f τ k = (law2 st ρ f M' τ k).map fun x => (x.1, x.2.1) := by
  have ms := A.ms; have mf := A.mf; have mM' := A.mM'
  induction k with
  | zero => rw [law, law2, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  | succ k ih =>
    have := (A.all k).prob
    rw [law, law2, ih, Measure.map_map (by fun_prop) (by fun_prop)]
    have a := Measure.map_prod_map (law2 st ρ f M' τ k) ρ (f := fun x => (x.1, x.2.1)) (g := id) (by fun_prop) measurable_id
    rw [Measure.map_id] at a
    rw [a, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- **Forward and backward martingales.** The second moment of the sum of `f` over `k` steps of the stationary chain. -/
theorem Both.sum_le (A : Both τ ρ st f g M M') (k : ℕ) :
    √(∫ x, x.2 ^ 2 ∂law st ρ f τ k) ≤ √(k * ∫ q, M q ^ 2 ∂τ.prod ρ) + √(k * ∫ q, M' q ^ 2 ∂τ.prod ρ) + 2 * √(∫ s, g s ^ 2 ∂τ) :=
        by
  have I := A.all k
  have := I.prob
  have mg := A.mg
  rw [A.law_eq k, integral_map (by fun_prop) (by fun_prop)]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = law2 st ρ f M' τ k := ⟨_, rfl⟩
  rw [← hY] at I ⊢
  have Lg : MemLp (fun x : S × ℝ × ℝ => g x.1) 2 Y := by
    have := A.Lg
    rw [← I.st] at this
    exact (memLp_map_measure_iff mg.aestronglyMeasurable measurable_fst.aemeasurable).mp this
  have vg : ∫ x : S × ℝ × ℝ, g x.1 ^ 2 ∂Y = ∫ s, g s ^ 2 ∂τ := by
    rw [← I.st, integral_map measurable_fst.aemeasurable (mg.pow_const 2).aestronglyMeasurable]
  have e : ∀ x : S × ℝ × ℝ, x.2.1 = (x.2.1 + g x.1 + x.2.2) + ((-1) * x.2.2 + (-1) * g x.1) := fun x => by ring
  have L1 : MemLp (fun x : S × ℝ × ℝ => (-1) * x.2.2) 2 Y := I.Lb.const_mul _
  have L2 : MemLp (fun x : S × ℝ × ℝ => (-1) * g x.1) 2 Y := Lg.const_mul _
  have a := tri I.LF (L1.add L2)
  have b := tri L1 L2
  have c1 : ∫ x : S × ℝ × ℝ, ((-1) * x.2.2) ^ 2 ∂Y = k * ∫ q, M' q ^ 2 ∂τ.prod ρ := by
    rw [← I.vb]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have c2 : ∫ x : S × ℝ × ℝ, ((-1) * g x.1) ^ 2 ∂Y = ∫ s, g s ^ 2 ∂τ := by
    rw [← vg]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have g0 : 0 ≤ ∫ s, g s ^ 2 ∂τ := integral_nonneg fun x => sq_nonneg _
  have M0 : 0 ≤ k * ∫ q, M q ^ 2 ∂τ.prod ρ := mul_nonneg k.cast_nonneg (integral_nonneg fun x => sq_nonneg _)
  have d : √(∫ x, (x.2.1 + g x.1 + x.2.2) ^ 2 ∂Y) ≤ √(∫ s, g s ^ 2 ∂τ) + √(k * ∫ q, M q ^ 2 ∂τ.prod ρ) := by
    rw [I.vF]
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, sq_sqrt g0, sq_sqrt M0]
    have : 0 ≤ √(∫ s, g s ^ 2 ∂τ) * √(k * ∫ q, M q ^ 2 ∂τ.prod ρ) := by positivity
    linarith
  rw [c1, c2] at b
  have e2 : ∫ x : S × ℝ × ℝ, x.2.1 ^ 2 ∂Y = ∫ x : S × ℝ × ℝ, ((x.2.1 + g x.1 + x.2.2) + ((-1) * x.2.2 + (-1) * g x.1)) ^ 2 ∂Y :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  change √(∫ x : S × ℝ × ℝ, x.2.1 ^ 2 ∂Y) ≤ _
  rw [e2]
  refine a.trans ?_
  change _ + √(∫ x : S × ℝ × ℝ, ((-1) * x.2.2 + (-1) * g x.1) ^ 2 ∂Y) ≤ _
  linarith

end both

/-! ### One kick -/

/-- The kick in the variable `r`. -/
noncomputable def rp (P C : E → E →L[ℝ] E) (y r ξ : E) : E := ((2 : ℝ) • P y r - r) + P y (C y ξ)

/-- **Exchangeability of a kick.** If `r` and `ξ` are independent standard Gaussian vectors, `(r, r⁺)` and `(r⁺, r)` have the
same law. -/
theorem swap {Z P C C' : E →L[ℝ] E} (D : Damp Z P) (adj : ∀ x z, ⟪C x, z⟫ = ⟪x, C' z⟫) (hC : ∀ x, ‖C' x‖ ^ 2 = ⟪Z x, x⟫) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun q => (q.1, ((2 : ℝ) • P q.1 - q.1) + P (C q.2))) =
      ((stdGaussian E).prod (stdGaussian E)).map fun q => (((2 : ℝ) • P q.1 - q.1) + P (C q.2), q.1) := by
  have p1 : IsProbabilityMeasure (((stdGaussian E).prod (stdGaussian E)).map (fun q =>
      (q.1, ((2 : ℝ) • P q.1 - q.1) + P (C q.2)))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have p2 : IsProbabilityMeasure (((stdGaussian E).prod (stdGaussian E)).map (fun q =>
      (((2 : ℝ) • P q.1 - q.1) + P (C q.2), q.1))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ext_pair fun a b => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ (a b : E) (q : E × E), ⟪q.1, a⟫ + ⟪((2 : ℝ) • P q.1 - q.1) + P (C q.2), b⟫ = ⟪q.1, a + ((2 : ℝ) • P b - b)⟫ + ⟪q.2,
      C' (P b)⟫ := fun a b q => by
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, D.symP, D.symP, adj, inner_add_right, inner_sub_right,
        real_inner_smul_right]; ring
  have e' : ∀ q : E × E, ⟪((2 : ℝ) • P q.1 - q.1) + P (C q.2), a⟫ + ⟪q.1, b⟫ = ⟪q.1, b + ((2 : ℝ) • P a - a)⟫ + ⟪q.2,
      C' (P a)⟫ := fun q => by
    rw [← e, add_comm]
  simp only [e, e']
  rw [prod_cf isN_std isN_std, prod_cf isN_std isN_std]
  simp only [inner_zero_left]
  have k : ∀ a b : E, ‖a + ((2 : ℝ) • P b - b)‖ ^ 2 + ‖C' (P b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ⟪a, (2 : ℝ) • P b - b⟫ :=
      fun a b => by
    have := D.balance b
    rw [norm_add_sq_real, hC]; linarith
  have k2 : ⟪a, (2 : ℝ) • P b - b⟫ = ⟪b, (2 : ℝ) • P a - a⟫ := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← D.symP, real_inner_comm a b,
        real_inner_comm b (P a)]
  have := (k a b).trans ((by rw [k2]; ring : _ = _).trans (k b a).symm)
  have := congrArg (fun r : ℝ => (r : ℂ)) this
  push_cast at this ⊢
  rw [this]

theorem joint {T : E → E →L[ℝ] E} (mT : ∀ x, Measurable fun y => T y x) : Measurable fun q : E × E => T q.1 q.2 := by
  let b := stdOrthonormalBasis ℝ E
  have e : (fun q : E × E => T q.1 q.2) = fun q => ∑ i, ⟪b i, q.2⟫ • T q.1 (b i) := by
    funext q
    conv_lhs => rw [← b.sum_repr q.2]
    rw [_root_.map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, b.repr_apply_apply]
  rw [e]
  exact Finset.measurable_sum _ fun i _ => (by fun_prop : Measurable fun q : E × E => ⟪b i,
      q.2⟫).smul ((mT (b i)).comp measurable_fst)

section kick

variable {Z P C C' : E → E →L[ℝ] E} (D : ∀ y, Damp (Z y) (P y)) (adj : ∀ y x z, ⟪C y x, z⟫ = ⟪x, C' y z⟫)
    (hC : ∀ y x, ‖C' y x‖ ^ 2 = ⟪Z y x, x⟫)
  (mZ : ∀ x, Measurable fun y => Z y x) (mP : ∀ x, Measurable fun y => P y x) (mC : ∀ x, Measurable fun y => C y x)

include mP mC in
theorem rp_meas : Measurable fun q : (E × E) × E => rp P C q.1.1 q.1.2 q.2 := by
  have m1 : Measurable fun q : (E × E) × E => P q.1.1 q.1.2 := (joint mP).comp measurable_fst
  have m2 : Measurable fun q : (E × E) × E => C q.1.1 q.2 := (joint mC).comp (measurable_fst.fst.prodMk measurable_snd)
  have m3 : Measurable fun q : (E × E) × E => P q.1.1 (C q.1.1 q.2) := (joint mP).comp (measurable_fst.fst.prodMk m2)
  unfold rp
  exact ((m1.const_smul _).sub measurable_fst.snd).add m3

include D adj hC mP mC in
/-- Exchangeability for midpoints with any law `η`. -/
theorem swap3 (η : Measure E) [IsProbabilityMeasure η] :
    ((η.prod (stdGaussian E)).prod (stdGaussian E)).map (fun q => ((q.1.1, q.1.2), rp P C q.1.1 q.1.2 q.2)) =
      ((η.prod (stdGaussian E)).prod (stdGaussian E)).map fun q => ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) := by
  have mr := rp_meas mP mC
  have m1 : Measurable fun q : (E × E) × E => ((q.1.1, q.1.2), rp P C q.1.1 q.1.2 q.2) :=
      (measurable_fst.fst.prodMk measurable_fst.snd).prodMk mr
  have m2 : Measurable fun q : (E × E) × E => ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) :=
      (measurable_fst.fst.prodMk mr).prodMk measurable_fst.snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf m1, lintegral_map hf m2]
  have as := (measurePreserving_prodAssoc η (stdGaussian E) (stdGaussian E))
  have t : ∀ g : (E × E) × E → ℝ≥0∞, Measurable g → ∫⁻ q, g q ∂(η.prod (stdGaussian E)).prod (stdGaussian E) =
      ∫⁻ y, ∫⁻ q, g ((y, q.1), q.2) ∂(stdGaussian E).prod (stdGaussian E) ∂η := fun g mg => by
    have mg' : Measurable fun q : E × (E × E) => g ((q.1, q.2.1), q.2.2) := mg.comp (by fun_prop)
    rw [← lintegral_prod (fun q : E × (E × E) => g ((q.1, q.2.1), q.2.2)) mg'.aemeasurable, ← as.lintegral_comp mg']
    rfl
  refine (t _ (hf.comp m1)).trans (Eq.trans ?_ (t _ (hf.comp m2)).symm)
  refine lintegral_congr fun y => ?_
  have s := swap (D y) (adj y) (hC y)
  have g1 : Measurable fun q : E × E => f ((y, q.1), q.2) := hf.comp (by fun_prop)
  have := congrArg (fun μ => ∫⁻ q, f ((y, q.1), q.2) ∂μ) s
  rwa [lintegral_map g1 (by fun_prop), lintegral_map g1 (by fun_prop)] at this

end kick

/-! ### The thermostat on a Gaussian target -/

/-- One step of the chain. The midpoint `y` chooses the damping `P y` and the noise `C y ξ`. -/
noncomputable def stp (H : E →L[ℝ] E) (P C : E → E →L[ℝ] E) (m : E) (h : ℝ) (q : (E × E) × E) : E × E :=
  let y := q.1.1 + (h / 2) • q.1.2
  let v := ((2 : ℝ) • P y q.1.2 - q.1.2) + P y (h • (-H (y - m)) + C y q.2)
  (y + (h / 2) • v, v)

/-- The midpoint. -/
noncomputable def yy (h : ℝ) (s : E × E) : E := s.1 + (h / 2) • s.2

/-- The velocity before the kick, without the half kick of the target. -/
noncomputable def rr (H : E →L[ℝ] E) (m : E) (h : ℝ) (s : E × E) : E := s.2 - (h / 2) • H (yy h s - m)

/-- The state before a kick, from the midpoint and `r`. -/
noncomputable def back (H : E →L[ℝ] E) (m : E) (h : ℝ) (p : E × E) : E × E :=
  (p.1 - (h / 2) • (p.2 + (h / 2) • H (p.1 - m)), p.2 + (h / 2) • H (p.1 - m))

/-- The state after a kick, from the midpoint and `r⁺`. -/
noncomputable def forth (H : E →L[ℝ] E) (m : E) (h : ℝ) (p : E × E) : E × E :=
  (p.1 + (h / 2) • (p.2 - (h / 2) • H (p.1 - m)), p.2 - (h / 2) • H (p.1 - m))

/-- The data of the chain: `J = H⁻¹`, `W = (1 - h² H / 4)⁻¹`, `P y = (1 + Z y / 4)⁻¹`, `C' y` is the adjoint of `C y` and
`C y (C' y) = Z y`. The laws `μ`, `ν` and `η` are those of the position, of the velocity and of the midpoint. -/
structure Data (Z P C C' : E → E →L[ℝ] E) (H J W : E →L[ℝ] E) (m : E) (h : ℝ) (μ ν η : Measure E) : Prop where
  D : ∀ y, Damp (Z y) (P y)
  adj : ∀ y x z, ⟪C y x, z⟫ = ⟪x, C' y z⟫
  hC : ∀ y x, ‖C' y x‖ ^ 2 = ⟪Z y x, x⟫
  mZ : ∀ x, Measurable fun y => Z y x
  mP : ∀ x, Measurable fun y => P y x
  mC : ∀ x, Measurable fun y => C y x
  h0 : 0 < h
  sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫
  sW : ∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫
  JH : ∀ x, J (H x) = x
  HJ : ∀ x, H (J x) = x
  hW : ∀ x, W x = x + (h ^ 2 / 4) • W (H x)
  WH : ∀ x, W (H x) = H (W x)
  W0 : ∀ x, 0 ≤ ⟪W x, x⟫
  hμ : IsN μ m fun t => ⟪J t, t⟫
  hν : IsN ν 0 fun t => ⟪W t, t⟫
  hη : IsN η m fun t => ⟪J (W t), t⟫

variable {Z P C C' : E → E →L[ℝ] E} {H J W : E →L[ℝ] E} {m : E} {h : ℝ} {μ ν η : Measure E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem yy_back (p : E × E) : yy h (back H m h p) = p.1 := by simp [yy, back]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rr_back (p : E × E) : rr H m h (back H m h p) = p.2 := by rw [rr, yy_back]; simp [back]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stp_eq (s : E × E) (ξ : E) : stp H P C m h (s, ξ) = forth H m h (yy h s, rp P C (yy h s) (rr H m h s) ξ) := by
  obtain ⟨y, hy⟩ : ∃ y, y = yy h s := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = H (y - m) := ⟨_, rfl⟩
  have k : ((2 : ℝ) • P y s.2 - s.2) + P y (h • (-e) + C y ξ) = rp P C y (s.2 - (h / 2) • e) ξ - (h / 2) • e := by
    rw [rp]; simp only [map_add, map_sub, map_smul, map_neg]; module
  have a : stp H P C m h (s, ξ) = (y + (h / 2) • (((2 : ℝ) • P y s.2 - s.2) + P y (h • (-e) + C y ξ)),
      ((2 : ℝ) • P y s.2 - s.2) + P y (h • (-e) + C y ξ)) := by
    rw [he, hy]; rfl
  rw [a, k, forth, rr, ← hy, ← he]

namespace Data

theorem mrp (S : Data Z P C C' H J W m h μ ν η) : Measurable fun q : (E × E) × E => rp P C q.1.1 q.1.2 q.2 := rp_meas S.mP S.mC

theorem mst (S : Data Z P C C' H J W m h μ ν η) : Measurable (stp H P C m h) := by
  have e : stp H P C m h = fun q => forth H m h (yy h q.1, rp P C (yy h q.1) (rr H m h q.1) q.2) := funext fun q =>
      stp_eq q.1 q.2
  have m1 : Measurable fun q : (E × E) × E => ((yy h q.1, rr H m h q.1), q.2) := by unfold rr yy; fun_prop
  have m2 := S.mrp.comp m1
  have m3 : Measurable fun q : (E × E) × E => (yy h q.1, rp P C (yy h q.1) (rr H m h q.1) q.2) :=
      (by unfold yy; fun_prop : Measurable fun q : (E × E) × E => yy h q.1).prodMk m2
  have m4 : Measurable (forth H m h) := by unfold forth; fun_prop
  rw [e]; exact m4.comp m3

theorem splits (S : Data Z P C C' H J W m h μ ν η) : μ.prod ν = (η.prod (stdGaussian E)).map (back H m h) :=
  split S.sH S.sJ S.sW S.JH S.HJ S.hW S.WH S.hμ S.hν S.hη

theorem prods (S : Data Z P C C' H J W m h μ ν η) :
    (μ.prod ν).prod (stdGaussian E) = ((η.prod (stdGaussian E)).prod (stdGaussian E)).map fun q => (back H m h q.1, q.2) := by
  have := S.hη.prob
  have mb : Measurable (back H m h) := by unfold back; fun_prop
  have a := Measure.map_prod_map (η.prod (stdGaussian E)) (stdGaussian E) (f := back H m h) (g := id) mb measurable_id
  rw [Measure.map_id, ← S.splits] at a
  exact a

/-- The midpoint has the law `η`. -/
theorem mid_law (S : Data Z P C C' H J W m h μ ν η) : (μ.prod ν).map (yy h) = η := by
  have := S.hη.prob
  have mb : Measurable (back H m h) := by unfold back; fun_prop
  have my : Measurable (yy h : E × E → E) := by unfold yy; fun_prop
  rw [S.splits, Measure.map_map my mb, show yy h ∘ back H m h = Prod.fst from funext yy_back, Measure.map_fst_prod]; simp

/-- `(y, r⁺)` has the law of `(y, r)`. -/
theorem after (S : Data Z P C C' H J W m h μ ν η) :
    ((η.prod (stdGaussian E)).prod (stdGaussian E)).map (fun q => (q.1.1, rp P C q.1.1 q.1.2 q.2)) = η.prod (stdGaussian E) := by
  have := S.hη.prob
  have mr := S.mrp
  have a := congrArg (Measure.map Prod.fst) (swap3 S.D S.adj S.hC S.mP S.mC η)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_fst (by fun_prop)] at a
  have b : ((η.prod (stdGaussian E)).prod (stdGaussian E)).map (fun q => q.1) = η.prod (stdGaussian E) :=
      by rw [Measure.map_fst_prod]; simp
  exact a.symm.trans b

theorem forth_law (S : Data Z P C C' H J W m h μ ν η) : (η.prod (stdGaussian E)).map (forth H m h) = μ.prod ν := by
  have := S.hη.prob; have := S.hμ.prob; have := S.hν.prob
  have mb : Measurable (back H m h) := by unfold back; fun_prop
  have mf : Measurable (forth H m h) := by unfold forth; fun_prop
  have ns : (stdGaussian E).map (fun x => -x) = stdGaussian E := ChiMoments.neg_law
  have e : η.prod (stdGaussian E) = (η.prod (stdGaussian E)).map (Prod.map id fun x => -x) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ns, Measure.map_id]
  have nν : ν.map (fun x => -x) = ν := by
    have a := S.hν.affine (-ContinuousLinearMap.id ℝ E) (fun t => -t) (fun x t => by simp) 0
    have e : (fun x => (-ContinuousLinearMap.id ℝ E) x + 0) = fun x : E => -x := by funext x; simp
    rw [e] at a
    exact a.ext (S.hν.congr (by simp) fun t => by simp)
  have c : forth H m h ∘ Prod.map id (fun x => -x) = Prod.map id (fun x => -x) ∘ back H m h := by
    funext p; refine Prod.ext ?_ ?_
    · simp only [forth, back, Function.comp_apply, Prod.map, id]; module
    · simp only [forth, back, Function.comp_apply, Prod.map, id]; module
  rw [e, Measure.map_map mf (by fun_prop), c, ← Measure.map_map (by fun_prop) mb, ← S.splits,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), nν, Measure.map_id]

/-- The step in the variables `y`, `r`, `ξ`. -/
theorem st_back (q : (E × E) × E) : stp H P C m h (back H m h q.1, q.2) = forth H m h (q.1.1, rp P C q.1.1 q.1.2 q.2) := by
  rw [stp_eq, yy_back, rr_back]

/-- `thm:midpoint`(i) for this chain: the law of position and velocity is invariant. -/
theorem inv (S : Data Z P C C' H J W m h μ ν η) : ((μ.prod ν).prod (stdGaussian E)).map (stp H P C m h) = μ.prod ν := by
  have mb : Measurable fun q : (E × E) × E => (back H m h q.1, q.2) := by unfold back; fun_prop
  have mf : Measurable (forth H m h) := by unfold forth; fun_prop
  have mr := S.mrp
  rw [S.prods, Measure.map_map S.mst mb, show stp H P C m h ∘ (fun q : (E × E) × E => (back H m h q.1, q.2)) =
    forth H m h ∘ fun q : (E × E) × E => (q.1.1, rp P C q.1.1 q.1.2 q.2) from funext st_back,
        ← Measure.map_map mf (by fun_prop), S.after, S.forth_law]

end Data

/-- The direction that splits the increment. -/
noncomputable def bb (Z : E → E →L[ℝ] E) (a y : E) : E := (1 / 2 : ℝ) • (a + (1 / 4 : ℝ) • Z y a)

/-- The martingale increment in the direction of time. -/
noncomputable def Mf (C : E → E →L[ℝ] E) (h : ℝ) (a : E) (q : (E × E) × E) : ℝ := 1 / 2 * ⟪a, C (yy h q.1) q.2⟫

/-- The martingale increment in reversed time, from the midpoint, `r⁺` and `r`. -/
noncomputable def Gb (Z P : E → E →L[ℝ] E) (a : E) (q : (E × E) × E) : ℝ := ⟪bb Z a q.1.1, q.2 -
    ((2 : ℝ) • P q.1.1 q.1.2 - q.1.2)⟫

/-- The same as a function of the state and the innovation. -/
noncomputable def Mb (Z P C : E → E →L[ℝ] E) (H : E →L[ℝ] E) (m : E) (h : ℝ) (a : E) (q : (E × E) × E) : ℝ :=
  Gb Z P a ((yy h q.1, rp P C (yy h q.1) (rr H m h q.1) q.2), rr H m h q.1)

namespace Data

theorem P_bb (S : Data Z P C C' H J W m h μ ν η) (a y : E) : P y (bb Z a y) = (1 / 2 : ℝ) • a :=
    by rw [bb, map_smul, (S.D y).inv]

/-- Before the exchange the increment is half of the noise along `a`. -/
theorem Gb_fwd (S : Data Z P C C' H J W m h μ ν η) (a : E) (q : (E × E) × E) :
    Gb Z P a (q.1, rp P C q.1.1 q.1.2 q.2) = 1 / 2 * ⟪a, C q.1.1 q.2⟫ := by
  rw [Gb, rp, add_sub_cancel_left, ← (S.D q.1.1).symP, S.P_bb, real_inner_smul_left]

theorem mbb (S : Data Z P C C' H J W m h μ ν η) (a : E) : Measurable (bb Z a) := by
  have := S.mZ a; unfold bb; fun_prop

theorem mGb (S : Data Z P C C' H J W m h μ ν η) (a : E) : Measurable (Gb Z P a) := by
  have m1 : Measurable fun q : (E × E) × E => P q.1.1 q.1.2 := (joint S.mP).comp measurable_fst
  have m2 : Measurable fun q : (E × E) × E => bb Z a q.1.1 := (S.mbb a).comp measurable_fst.fst
  exact m2.inner (measurable_snd.sub ((m1.const_smul _).sub measurable_fst.snd))

theorem mMf (S : Data Z P C C' H J W m h μ ν η) (a : E) : Measurable (Mf C h a) := by
  have m0 : Measurable fun q : (E × E) × E => (yy h q.1, q.2) := by unfold yy; fun_prop
  have m1 : Measurable fun q : (E × E) × E => C (yy h q.1) q.2 := (joint S.mC).comp m0
  exact (measurable_const.inner m1).const_mul _

theorem mMb (S : Data Z P C C' H J W m h μ ν η) (a : E) : Measurable (Mb Z P C H m h a) := by
  have m1 : Measurable fun q : (E × E) × E => ((yy h q.1, rr H m h q.1), q.2) := by unfold rr yy; fun_prop
  have m2 := S.mrp.comp m1
  have m3 : Measurable fun q : (E × E) × E => ((yy h q.1, rp P C (yy h q.1) (rr H m h q.1) q.2), rr H m h q.1) :=
    ((by unfold yy; fun_prop : Measurable fun q : (E × E) × E => yy h q.1).prodMk m2).prodMk (by unfold rr yy; fun_prop)
  exact (S.mGb a).comp m3

/-- The variance of the noise along `a`, given the midpoint. -/
theorem var (S : Data Z P C C' H J W m h μ ν η) (a y : E) : MemLp (fun ξ => 1 / 2 * ⟪a, C y ξ⟫) 2 (stdGaussian E) ∧
    ∫ ξ, 1 / 2 * ⟪a, C y ξ⟫ ∂stdGaussian E = 0 ∧ ∫ ξ, (1 / 2 * ⟪a, C y ξ⟫) ^ 2 ∂stdGaussian E = 1 / 4 * ⟪Z y a, a⟫ := by
  obtain ⟨g1, g2, g3⟩ := gm (C' y a)
  have e : ∀ ξ, ⟪a, C y ξ⟫ = ⟪C' y a, ξ⟫ := fun ξ => by rw [real_inner_comm, S.adj, real_inner_comm]
  simp only [e, mul_pow]
  refine ⟨g1.const_mul _, by rw [integral_const_mul, g2, mul_zero], ?_⟩
  rw [integral_const_mul, g3, S.hC]; norm_num

theorem LMf (S : Data Z P C C' H J W m h μ ν η) {a : E} (iZ : Integrable (fun y => ⟪Z y a, a⟫) η) :
    MemLp (Mf C h a) 2 ((μ.prod ν).prod (stdGaussian E)) ∧
    ∫ q, Mf C h a q ^ 2 ∂(μ.prod ν).prod (stdGaussian E) = 1 / 4 * ∫ y, ⟪Z y a, a⟫ ∂η := by
  have := S.hη.prob; have := S.hμ.prob; have := S.hν.prob
  have my : Measurable (yy h : E × E → E) := by unfold yy; fun_prop
  have mM := S.mMf a
  have i : Integrable (fun s : E × E => 1 / 4 * ⟪Z (yy h s) a, a⟫) (μ.prod ν) := by
    have i0 := iZ
    rw [← S.mid_law] at i0
    exact ((integrable_map_measure i0.aestronglyMeasurable my.aemeasurable).mp i0).const_mul _
  have v : ∀ s : E × E, ∫ ξ, Mf C h a (s, ξ) ^ 2 ∂stdGaussian E = 1 / 4 * ⟪Z (yy h s) a, a⟫ := fun s => (S.var a (yy h s)).2.2
  have I : Integrable (fun q => Mf C h a q ^ 2) ((μ.prod ν).prod (stdGaussian E)) := by
    refine (integrable_prod_iff (mM.pow_const 2).aestronglyMeasurable).mpr ⟨Eventually.of_forall fun s =>
        (S.var a (yy h s)).1.integrable_sq, ?_⟩
    have e : (fun s : E × E => ∫ ξ, ‖Mf C h a (s, ξ) ^ 2‖ ∂stdGaussian E) = fun s => 1 / 4 * ⟪Z (yy h s) a, a⟫ := by
      funext s; rw [← v s]; exact integral_congr_ae (Eventually.of_forall fun ξ => by simp)
    rw [e]; exact i
  refine ⟨(memLp_two_iff_integrable_sq mM.aestronglyMeasurable).mpr I, ?_⟩
  rw [integral_prod _ I]
  simp only [v]
  rw [integral_const_mul]
  congr 1
  rw [← S.mid_law] at iZ
  conv_rhs => rw [← S.mid_law]
  rw [integral_map my.aemeasurable iZ.aestronglyMeasurable]

/-- The kick exchanges the roles of `r` and `r⁺`. -/
theorem trade (S : Data Z P C C' H J W m h μ ν η) : ((η.prod (stdGaussian E)).prod (stdGaussian E)).map (fun q =>
    (q.1, rp P C q.1.1 q.1.2 q.2)) =
    ((η.prod (stdGaussian E)).prod (stdGaussian E)).map fun q => ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) := by
  have := S.hη.prob
  exact swap3 S.D S.adj S.hC S.mP S.mC η

/-- In the variables `y`, `r`, `ξ` the increments in the two directions of time are the two sides of the exchange. -/
theorem Mb_back (a : E) (q : (E × E) × E) : Mb Z P C H m h a (back H m h q.1, q.2) =
    Gb Z P a ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) := by
  rw [Mb, yy_back, rr_back]

theorem Mf_back (a : E) (q : (E × E) × E) : Mf C h a (back H m h q.1, q.2) = 1 / 2 * ⟪a, C q.1.1 q.2⟫ := by rw [Mf, yy_back]

theorem LMb (S : Data Z P C C' H J W m h μ ν η) {a : E} (iZ : Integrable (fun y => ⟪Z y a, a⟫) η) :
    MemLp (Mb Z P C H m h a) 2 ((μ.prod ν).prod (stdGaussian E)) ∧
    ∫ q, Mb Z P C H m h a q ^ 2 ∂(μ.prod ν).prod (stdGaussian E) = 1 / 4 * ∫ y, ⟪Z y a, a⟫ ∂η := by
  have := S.hη.prob
  obtain ⟨L, v⟩ := S.LMf iZ
  have mb : Measurable fun q : (E × E) × E => (back H m h q.1, q.2) := by unfold back; fun_prop
  have mr := S.mrp
  have m1 : Measurable fun q : (E × E) × E => (q.1, rp P C q.1.1 q.1.2 q.2) := by fun_prop
  have m2 : Measurable fun q : (E × E) × E => ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) := by fun_prop
  have mG := S.mGb a
  have mM := S.mMf a
  have mM' := S.mMb a
  rw [S.prods] at L v ⊢
  rw [memLp_map_measure_iff mM.aestronglyMeasurable mb.aemeasurable] at L
  rw [integral_map mb.aemeasurable (mM.pow_const 2).aestronglyMeasurable] at v
  rw [memLp_map_measure_iff mM'.aestronglyMeasurable mb.aemeasurable,
      integral_map mb.aemeasurable (mM'.pow_const 2).aestronglyMeasurable]
  have e1 : (Mf C h a ∘ fun q : (E × E) × E => (back H m h q.1, q.2)) = Gb Z P a ∘ fun q => (q.1, rp P C q.1.1 q.1.2 q.2) := by
    funext q; exact (Mf_back a q).trans (S.Gb_fwd a q).symm
  have e2 : (Mb Z P C H m h a ∘ fun q : (E × E) × E => (back H m h q.1, q.2)) = Gb Z P a ∘ fun q =>
      ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) :=
    funext (Mb_back a)
  rw [e1, ← memLp_map_measure_iff mG.aestronglyMeasurable m1.aemeasurable, S.trade,
      memLp_map_measure_iff mG.aestronglyMeasurable m2.aemeasurable] at L
  refine ⟨by rw [e2]; exact L, ?_⟩
  rw [← v]
  have a1 := integral_map m1.aemeasurable (mG.pow_const 2).aestronglyMeasurable (μ :=
      (η.prod (stdGaussian E)).prod (stdGaussian E))
  have a2 := integral_map m2.aemeasurable (mG.pow_const 2).aestronglyMeasurable (μ :=
      (η.prod (stdGaussian E)).prod (stdGaussian E))
  rw [S.trade] at a1
  have a3 := a2.symm.trans a1
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
      (a3.trans (integral_congr_ae (Eventually.of_forall fun q => ?_)))
  · dsimp only; rw [Mb_back]
  · dsimp only; rw [Mf_back, S.Gb_fwd]

/-- Given the new state, the increment in reversed time has mean zero. -/
theorem bwd (S : Data Z P C C' H J W m h μ ν η) {a : E} (iZ : Integrable (fun y => ⟪Z y a, a⟫) η) {φ : E × E → ℝ}
    (mφ : Measurable φ)
    (hφ : MemLp φ 2 (μ.prod ν)) : ∫ q, Mb Z P C H m h a q * φ (stp H P C m h q) ∂(μ.prod ν).prod (stdGaussian E) = 0 := by
  have := S.hη.prob
  obtain ⟨L, -⟩ := S.LMf iZ
  have mb : Measurable fun q : (E × E) × E => (back H m h q.1, q.2) := by unfold back; fun_prop
  have mf : Measurable (forth H m h) := by unfold forth; fun_prop
  have mr := S.mrp
  have m1 : Measurable fun q : (E × E) × E => (q.1, rp P C q.1.1 q.1.2 q.2) := by fun_prop
  have m2 : Measurable fun q : (E × E) × E => ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) := by fun_prop
  have mG := S.mGb a
  have mM := S.mMf a
  have mM' := S.mMb a
  obtain ⟨F, hF⟩ : ∃ F : (E × E) × E → ℝ, F = fun q => Gb Z P a q * φ (forth H m h q.1) := ⟨_, rfl⟩
  have mF : Measurable F := by rw [hF]; exact mG.mul ((mφ.comp mf).comp measurable_fst)
  have mQ : Measurable fun q => Mb Z P C H m h a q * φ (stp H P C m h q) := mM'.mul (mφ.comp S.mst)
  rw [S.prods, integral_map mb.aemeasurable mQ.aestronglyMeasurable]
  have a1 := integral_map m1.aemeasurable mF.aestronglyMeasurable (μ := (η.prod (stdGaussian E)).prod (stdGaussian E))
  have a2 := integral_map m2.aemeasurable mF.aestronglyMeasurable (μ := (η.prod (stdGaussian E)).prod (stdGaussian E))
  rw [S.trade] at a1
  have e1 : ∀ q : (E × E) × E, Mb Z P C H m h a (back H m h q.1, q.2) * φ (stp H P C m h (back H m h q.1, q.2)) =
      F ((q.1.1, rp P C q.1.1 q.1.2 q.2), q.1.2) := fun q => by rw [hF, Mb_back, st_back]
  have e2 : ∀ q : (E × E) × E, F (q.1, rp P C q.1.1 q.1.2 q.2) = 1 / 2 * ⟪a, C q.1.1 q.2⟫ * φ (forth H m h q.1) := fun q => by
    rw [hF]; dsimp only; rw [S.Gb_fwd]
  simp only [e1]
  rw [← a2, a1]
  simp only [e2]
  -- the noise is independent of the state before the kick
  rw [S.prods, memLp_map_measure_iff mM.aestronglyMeasurable mb.aemeasurable] at L
  have L' : MemLp (fun q : (E × E) × E => 1 / 2 * ⟪a, C q.1.1 q.2⟫) 2 ((η.prod (stdGaussian E)).prod (stdGaussian E)) :=
    L.ae_eq (Eventually.of_forall fun q => Mf_back a q)
  have Lφ : MemLp (fun q : (E × E) × E => φ (forth H m h q.1)) 2 ((η.prod (stdGaussian E)).prod (stdGaussian E)) := by
    rw [← S.forth_law, memLp_map_measure_iff mφ.aestronglyMeasurable mf.aemeasurable] at hφ
    exact MemLp.comp_fst (f := φ ∘ forth H m h) hφ _
  rw [integral_prod (fun q : (E × E) × E => 1 / 2 * ⟪a, C q.1.1 q.2⟫ * φ (forth H m h q.1)) (L'.integrable_mul Lφ)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
  change ∫ ξ, 1 / 2 * ⟪a, C p.1 ξ⟫ * φ (forth H m h p) ∂stdGaussian E = 0
  rw [integral_mul_const, (S.var a p.1).2.1, zero_mul]

/-- **The observable as a sum of martingale increments.** -/
theorem both (S : Data Z P C C' H J W m h μ ν η) {w : E} (iZ : Integrable (fun y => ⟪Z y (J w), J w⟫) η) :
    Both (μ.prod ν) (stdGaussian E) (stp H P C m h) (fun s => ⟪w, yy h s - m⟫) (fun s => ⟪h⁻¹ • J w, s.2⟫) (Mf C h (h⁻¹ • J w))
      (Mb Z P C H m h (h⁻¹ • J w)) := by
  have h0 := S.h0.ne'
  obtain ⟨a, ha⟩ : ∃ a, a = h⁻¹ • J w := ⟨_, rfl⟩
  have iZ' : Integrable (fun y => ⟪Z y a, a⟫) η := by
    have e : (fun y => ⟪Z y a, a⟫) = fun y => h⁻¹ ^ 2 * ⟪Z y (J w), J w⟫ := by
      funext y; rw [ha, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [e]; exact iZ.const_mul _
  rw [← ha]
  have Lν : MemLp (fun v => ⟪a, v⟫) 2 ν := (S.hν.moments a (S.W0 a)).1
  have := S.hμ.prob; have := S.hν.prob
  refine ⟨S.mst, S.inv,
      by unfold yy; fun_prop, by fun_prop, S.mMf a, S.mMb a, Lν.comp_snd _, (S.LMf iZ').1, (S.LMb iZ').1, fun s ξ => ?_,
    fun s => (S.var a (yy h s)).2.1, fun φ mφ hφ => S.bwd iZ' mφ hφ⟩
  obtain ⟨y, hy⟩ : ∃ y, y = yy h s := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = rr H m h s := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = rp P C y r ξ := ⟨_, rfl⟩
  have e1 : (stp H P C m h (s, ξ)).2 = r' - (h / 2) • H (y - m) := by rw [stp_eq, ← hy, ← hr, ← hr']; rfl
  have e2 : s.2 = r + (h / 2) • H (y - m) := by rw [hr, rr, ← hy]; abel
  have e3 : Mf C h a (s, ξ) = ⟪bb Z a y, r' - ((2 : ℝ) • P y r - r)⟫ := by
    have := S.Gb_fwd a ((y, r), ξ)
    rw [Mf, ← hy]
    dsimp only at this ⊢
    rw [← this, Gb, ← hr']
  have e4 : Mb Z P C H m h a (s, ξ) = ⟪bb Z a y, r - ((2 : ℝ) • P y r' - r')⟫ := by
    rw [Mb]; dsimp only; rw [← hy, ← hr, ← hr', Gb]
  have e5 : ⟪bb Z a y, r' - ((2 : ℝ) • P y r - r)⟫ - ⟪bb Z a y, r - ((2 : ℝ) • P y r' - r')⟫ = ⟪a, r' - r⟫ := by
    have k : ∀ x, ⟪bb Z a y, P y x⟫ = 1 / 2 * ⟪a, x⟫ := fun x => by rw [← (S.D y).symP, S.P_bb, real_inner_smul_left]
    simp only [inner_sub_right, real_inner_smul_right, k]; ring
  have e6 : ⟪w, y - m⟫ = h * ⟪a, H (y - m)⟫ := by
    rw [ha, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, ← S.sH, S.HJ]
  rw [e3, e4, add_sub_assoc, e5, ← hy, e6, e1, e2]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]; ring

/-- **`thm:control`(v), noise that depends on the state.** The chain starts in its stationary law. For every number `k` of steps
the sum of the centered midpoints along `w` has at most the second moment that the covariance `Z(y)` gives on average over the
midpoints, up to the two ends. -/
theorem cost (S : Data Z P C C' H J W m h μ ν η) {w : E} (iZ : Integrable (fun y => ⟪Z y (J w), J w⟫) η) (k : ℕ) :
    ∫ x, x.2 ^ 2 ∂law (stp H P C m h) (stdGaussian E) (fun s => ⟪w, yy h s - m⟫) (μ.prod ν) k ≤
      (√(k * ((∫ y, ⟪Z y (J w), J w⟫ ∂η) / h ^ 2)) + 2 * √⟪W (h⁻¹ • J w), h⁻¹ • J w⟫) ^ 2 := by
  have := S.hμ.prob; have := S.hν.prob
  obtain ⟨a, ha⟩ : ∃ a, a = h⁻¹ • J w := ⟨_, rfl⟩
  have e : (fun y => ⟪Z y a, a⟫) = fun y => h⁻¹ ^ 2 * ⟪Z y (J w), J w⟫ := by
    funext y; rw [ha, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  have iZ' : Integrable (fun y => ⟪Z y a, a⟫) η := by rw [e]; exact iZ.const_mul _
  have V : ∫ y, ⟪Z y a, a⟫ ∂η = (∫ y, ⟪Z y (J w), J w⟫ ∂η) / h ^ 2 := by rw [e, integral_const_mul]; field_simp
  have B := (S.both iZ).sum_le k
  rw [← ha, (S.LMf iZ').2, (S.LMb iZ').2, V] at B
  have vg : ∫ s : E × E, ⟪a, s.2⟫ ^ 2 ∂μ.prod ν = ⟪W a, a⟫ := by
    obtain ⟨l1, l2, l3⟩ := S.hν.moments a (S.W0 a)
    rw [integral_fun_snd (f := fun v => ⟪a, v⟫ ^ 2)]
    rw [variance_eq_sub l1, l2, inner_zero_right] at l3
    have : ∫ v, ⟪a, v⟫ ^ 2 ∂ν = ⟪W a, a⟫ := by rw [← l3]; simp
    rw [this]; simp
  rw [vg] at B
  rw [← ha]
  obtain ⟨U, hU⟩ : ∃ U, U = (∫ y, ⟪Z y (J w), J w⟫ ∂η) / h ^ 2 := ⟨_, rfl⟩
  rw [← hU] at B ⊢
  have half : √((k:ℝ) * (1 / 4 * U)) = 1 / 2 * √(k * U) := by
    rw [show (k:ℝ) * (1 / 4 * U) = (1 / 2) ^ 2 * (k * U) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  rw [half] at B
  have I0 : 0 ≤ ∫ x, x.2 ^ 2 ∂law (stp H P C m h) (stdGaussian E) (fun s => ⟪w, yy h s - m⟫) (μ.prod ν) k :=
      integral_nonneg fun x => sq_nonneg _
  rw [← sq_sqrt I0]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (B.trans (le_of_eq (by ring))) 2

/-- The same bound for the average of `k` midpoints, in units of the cost: `B` is the number of datum-gradients of one step, and
`V` is the variance of the target along `w`. For long runs the cost is at most `B` times the mean of `⟪Z(y) H⁻¹ w, H⁻¹ w⟫ / h²`
over the midpoints, divided by `V`. -/
theorem cost_avg (S : Data Z P C C' H J W m h μ ν η) {w : E} (iZ : Integrable (fun y => ⟪Z y (J w), J w⟫) η) {k : ℕ}
    (hk : 0 < k) {B V : ℝ}
    (B0 : 0 ≤ B) (V0 : 0 < V) :
    (k * B) * (∫ x, ((k : ℝ)⁻¹ * x.2) ^ 2 ∂law (stp H P C m h) (stdGaussian E) (fun s => ⟪w, yy h s - m⟫) (μ.prod ν) k) / V ≤
      (√(B * ((∫ y, ⟪Z y (J w), J w⟫ ∂η) / h ^ 2) / V) + 2 * √(B * ⟪W (h⁻¹ • J w), h⁻¹ • J w⟫ / V) / √k) ^ 2 := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have c := S.cost iZ k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ x, x.2 ^ 2 ∂law (stp H P C m h) (stdGaussian E) (fun s => ⟪w, yy h s - m⟫) (μ.prod ν) k := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = (∫ y, ⟪Z y (J w), J w⟫ ∂η) / h ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪W (h⁻¹ • J w), h⁻¹ • J w⟫ := ⟨_, rfl⟩
  rw [← hY, ← hU, ← hA] at c
  have e : ∫ x, ((k : ℝ)⁻¹ * x.2) ^ 2 ∂law (stp H P C m h) (stdGaussian E) (fun s => ⟪w, yy h s - m⟫) (μ.prod ν) k =
      (k:ℝ)⁻¹ ^ 2 * Y := by
    rw [hY, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  rw [e, ← hU, ← hA]
  have s0 : 0 < √(k:ℝ) := sqrt_pos.mpr k0
  have b1 : √(B * U / V) = √(B / V) * √U := by rw [← sqrt_mul (by positivity)]; congr 1; ring
  have b2 : √(B * A / V) = √(B / V) * √A := by rw [← sqrt_mul (by positivity)]; congr 1; ring
  have b3 : √(k * U) = √k * √U := sqrt_mul k0.le _
  have b4 : √(B / V) ^ 2 = B / V := sq_sqrt (by positivity)
  have b5 : √(k:ℝ) ^ 2 = k := sq_sqrt k0.le
  calc _ = B / V * (Y / k) := by field_simp
    _ ≤ B / V * ((√(k * U) + 2 * √A) ^ 2 / k) := by gcongr
    _ = _ := by
      rw [b1, b2, b3, show √(B / V) * √U + 2 * (√(B / V) * √A) / √k = √(B / V) *
          ((√k * √U + 2 * √A) / √k) by field_simp, mul_pow, b4,
        div_pow, b5]

end Data

/-- **The setting exists** for every symmetric positive definite precision `H` with `h² H ≤ g < 4` and every measurable size
`z(y) ≥ 0` of the noise. -/
theorem exists_data {H : E →L[ℝ] E} {h g : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (g0 : 0 < g) (g4 : g < 4)
    (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (m : E) {z : E → ℝ} (mz : Measurable z) (z0 : ∀ y, 0 ≤ z y) :
    ∃ J W, ∃ μ ν η : Measure E, Data (fun y => z y • ContinuousLinearMap.id ℝ E)
        (fun y => (1 + z y / 4)⁻¹ • ContinuousLinearMap.id ℝ E)
      (fun y => √(z y) • ContinuousLinearMap.id ℝ E) (fun y => √(z y) • ContinuousLinearMap.id ℝ E) H J W m h μ ν η := by
  have H0 : ∀ x, 0 ≤ ⟪H x, x⟫ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (posH x hx).le
  obtain ⟨J, HJ, JH⟩ := NoiseLimit.inverse H posH
  obtain ⟨W, hW, sW, W1⟩ := CostControl.inverse_half sH H0 g0 g4 hg
  have sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫ := fun x y => by
    conv_lhs => rw [← HJ y]
    rw [← sH, HJ]
  have J0 : ∀ x, 0 ≤ ⟪J x, x⟫ := fun x => by have := H0 (J x); rwa [HJ, real_inner_comm] at this
  have W0 : ∀ x, 0 ≤ ⟪W x, x⟫ := fun x => by rw [real_inner_comm]; exact (sq_nonneg _).trans (W1 x)
  have hW' : ∀ x, W x = x + (h ^ 2 / 4) • W (H x) := fun x => by
    have := hW x
    rw [map_sub, map_smul] at this
    exact (sub_eq_iff_eq_add.mp this)
  have h1 : ∀ x, W x - (h ^ 2 / 4) • H (W x) = x := fun x => ext_inner_right ℝ fun y => by
    rw [inner_sub_left, real_inner_smul_left, sH, sW, sW, ← real_inner_smul_right, ← inner_sub_right, ← map_smul, ← map_sub, hW]
  have hh : (h ^ 2 / 4 : ℝ) ≠ 0 := by positivity
  have WH : ∀ x, W (H x) = H (W x) := fun x => by
    have k : (h ^ 2 / 4) • W (H x) = (h ^ 2 / 4) • H (W x) := by
      rw [← sub_eq_iff_eq_add'.mpr (hW' x), sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', h1]
    exact smul_right_injective E hh k
  have JW : ∀ x, J (W x) = J x + (h ^ 2 / 4) • W x := fun x => by
    conv_lhs => rw [hW' x, map_add, map_smul, WH, JH]
  obtain ⟨μ, hμ⟩ := GaussOp.exists_isN m J sJ J0
  obtain ⟨ν, hν⟩ := GaussOp.exists_isN 0 W sW W0
  obtain ⟨η, hη⟩ := GaussOp.exists_isN m (J ∘L W) (fun x y => by
    change ⟪J (W x), y⟫ = ⟪x, J (W y)⟫
    rw [JW, JW, inner_add_left, inner_add_right, sJ, real_inner_smul_left, real_inner_smul_right, sW]) fun x => by
      change 0 ≤ ⟪J (W x), x⟫
      rw [JW, inner_add_left, real_inner_smul_left]
      have := J0 x; have := W0 x; positivity
  have ap : ∀ (r : ℝ) (x : E), (r • ContinuousLinearMap.id ℝ E) x = r • x := fun _ _ => rfl
  refine ⟨J, W, μ, ν, η, ⟨fun y => ⟨fun x x' => ?_, fun x => ?_, fun x => ?_⟩, fun y x x' => ?_, fun y x => ?_, fun x => ?_,
      fun x => ?_, fun x => ?_, h0, sH, sJ, sW, JH,
    HJ, hW', WH, W0, hμ, hν, hη⟩⟩
  · rw [ap, ap, real_inner_smul_left, real_inner_smul_right]
  · rw [ap, real_inner_smul_left, real_inner_self_eq_norm_sq]; have := z0 y; positivity
  · have : 1 + z y / 4 ≠ 0 := by have := z0 y; positivity
    rw [ap, ap, show x + (1 / 4 : ℝ) • z y • x = (1 + z y / 4) • x by module, smul_smul, inv_mul_cancel₀ this, one_smul]
  · rw [ap, ap, real_inner_smul_left, real_inner_smul_right]
  · rw [ap, ap, norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt (z0 y), real_inner_smul_left, real_inner_self_eq_norm_sq]
  · simp only [ap]; exact mz.smul_const x
  · simp only [ap]; exact (((mz.div_const 4).const_add 1).inv).smul_const x
  · simp only [ap]; exact mz.sqrt.smul_const x

end RTS.CostState
