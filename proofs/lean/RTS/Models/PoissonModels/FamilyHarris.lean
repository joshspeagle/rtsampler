import RTS.Models.PoissonModels.FamilyOverlap
import RTS.Directional.Harris.HarrisExplicitRate

/-!
# Geometric decay, uniform over a family (third part of `MdlDec`)

`contract` is the argument of Hairer and Mattingly for a family of laws `T z` with a drift for a weight `W` and overlap of the laws of any
two points with weight at most `R`. (`BiasHarris.contract` asks for one common part of all these laws.) `contraction` applies it to the
law of the chain after unit time, and `decay` iterates it. All constants come from the family.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.MdlDecHarris

open ShiftedNoise KineticChain Schedules MdlDefs MdlDecFoster MdlDecOver ChainPoisson
open BiasHarris (betaC deltaC const_pos)

section general

variable {X : Type*} [MeasurableSpace X]

/-- One step contracts weighted oscillations, with constants that depend on `lam`, `K` and the size `ε` of the overlap. -/
theorem contract {T : X → Measure X} [∀ z, IsProbabilityMeasure (T z)] {W : X → ℝ} {lam K R ε : ℝ} (W1 : ∀ z, 1 ≤ W z)
    (l0 : 0 ≤ lam) (hl : lam < 1) (K0 : 0 < K) (ε0 : 0 < ε)
    (int : ∀ z, Integrable W (T z) ∧ ∫ y, W y ∂T z ≤ lam * W z + K) (big : 4 * K / (1 - lam) + 1 ≤ R)
    (ovl : ∀ z z', W z ≤ R → W z' ≤ R → ∀ g : X → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
      |∫ y, g y ∂T z - ∫ y, g y ∂T z'| ≤ 2 * (1 - ε)) {f : X → ℝ} {A : ℝ} (A0 : 0 ≤ A) (mf : Measurable f)
    (hf : ∀ z z', |f z - f z'| ≤ A * (2 + betaC K ε * W z + betaC K ε * W z')) (z z' : X) :
    |∫ y, f y ∂T z - ∫ y, f y ∂T z'| ≤ (1 - deltaC lam K ε) * A * (2 + betaC K ε * W z + betaC K ε * W z') := by
  have l1 : 0 < 1 - lam := by linarith
  obtain ⟨β0, δ0, -⟩ := const_pos hl l0 K0 ε0
  obtain ⟨β, hβ⟩ : ∃ β, β = betaC K ε := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = deltaC lam K ε := ⟨_, rfl⟩
  rw [← hβ] at β0 hf ⊢
  rw [← hδ] at δ0 ⊢
  have βK : 2 * β * K = ε := by rw [hβ]; unfold betaC; field_simp
  have δ1 : δ ≤ (1 - lam) / 4 := by rw [hδ]; exact min_le_left _ _
  have δ2 : δ ≤ ε / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ β * (1 - lam) / 8 := by rw [hδ, hβ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have W0 : ∀ z, 0 < W z := fun z => zero_lt_one.trans_le (W1 z)
  -- a center, and the split into a bounded part and a part below the weight
  obtain ⟨c, hc⟩ : ∃ c, ∀ z, |f z - c| ≤ A * (1 + β * W z) := by
    have : Nonempty X := ⟨z⟩
    have up : ∀ z z', f z - A * (1 + β * W z) ≤ f z' + A * (1 + β * W z') := fun z z' => by
      have := (le_abs_self _).trans (hf z z'); linarith
    have bdd : BddAbove (Set.range fun z => f z - A * (1 + β * W z)) :=
      ⟨f z + A * (1 + β * W z), by rintro _ ⟨y, rfl⟩; exact up y z⟩
    refine ⟨⨆ z, (f z - A * (1 + β * W z)), fun y => abs_le.mpr ⟨?_, ?_⟩⟩
    · have := ciSup_le fun x => up x y; linarith
    · have := le_ciSup bdd y; beta_reduce at this; linarith
  let g₁ : X → ℝ := fun z => max (-A) (min A (f z - c))
  let g₂ : X → ℝ := fun z => f z - c - g₁ z
  have m1 : Measurable g₁ := measurable_const.max (measurable_const.min (mf.sub_const c))
  have b1 : ∀ z, |g₁ z| ≤ A := fun z =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have b2 : ∀ z, |g₂ z| ≤ A * β * W z := fun z => by
    have k := abs_le.mp (hc z)
    have w := mul_nonneg (mul_nonneg A0 β0.le) (W0 z).le
    simp only [g₂, g₁]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      rcases max_cases (-A) (min A (f z - c)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      rcases min_cases A (f z - c) with ⟨e', _⟩ | ⟨e', _⟩ <;> (try rw [e']) <;> linarith
  have i1 : ∀ z, Integrable g₁ (T z) := fun z => Integrable.of_bound m1.aestronglyMeasurable A (.of_forall b1)
  have i2 : ∀ z, Integrable g₂ (T z) := fun z =>
    ((int z).1.const_mul (A * β)).mono' ((mf.sub_const c).sub m1).aestronglyMeasurable (.of_forall b2)
  have dec : ∀ z, ∫ y, f y ∂T z = ∫ y, g₁ y ∂T z + ∫ y, g₂ y ∂T z + c := fun z => by
    have e : f = fun z => g₁ z + g₂ z + c := by funext z; simp only [g₂]; ring
    conv_lhs => rw [e]
    have k1 : ∫ y, (g₁ y + g₂ y + c) ∂T z = ∫ y, (g₁ y + g₂ y) ∂T z + ∫ _, c ∂T z :=
      integral_add ((i1 z).add (i2 z)) (integrable_const c)
    rw [k1, integral_add (i1 z) (i2 z)]; simp
  have e2 : ∀ z, |∫ y, g₂ y ∂T z| ≤ A * β * (lam * W z + K) := fun z => by
    refine (norm_integral_le_of_norm_le (f := g₂) ((int z).1.const_mul (A * β)) (.of_forall b2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (int z).2 (mul_nonneg A0 β0.le)
  have t : |∫ y, f y ∂T z - ∫ y, f y ∂T z'| ≤ |∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z'| +
      A * β * (lam * W z + K) + A * β * (lam * W z' + K) := by
    rw [dec z, dec z']
    have x := abs_le.mp (e2 z)
    have x' := abs_le.mp (e2 z')
    have y1 := le_abs_self (∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z')
    have y2 := neg_abs_le (∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z')
    exact abs_le.mpr ⟨by linarith [x.1, x.2, x'.1, x'.2], by linarith [x.1, x.2, x'.1, x'.2]⟩
  have Wz := W0 z
  have Wz' := W0 z'
  obtain ⟨Sg, hS⟩ : ∃ Sg, Sg = W z + W z' := ⟨_, rfl⟩
  have S0 : 0 < Sg := by rw [hS]; positivity
  rcases le_or_gt R Sg with hR | hR
  · -- large weights: the drift
    have e1 : ∀ z, |∫ y, g₁ y ∂T z| ≤ A := fun z => by
      simpa using norm_integral_le_of_norm_le_const (μ := T z) (f := g₁) (.of_forall b1)
    have e3 : |∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z'| ≤ 2 * A := (abs_sub _ _).trans (by linarith [e1 z, e1 z'])
    have r1 : 4 * K + (1 - lam) ≤ Sg * (1 - lam) := by
      have := mul_le_mul_of_nonneg_right (big.trans hR) l1.le
      rwa [add_mul, div_mul_cancel₀ _ l1.ne', one_mul] at this
    have key : 2 + β * lam * Sg + 2 * β * K ≤ (1 - δ) * (2 + β * Sg) := by
      have u := mul_le_mul_of_nonneg_left r1 β0.le
      have v := mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ β * Sg)
      nlinarith
    calc _ ≤ _ := t
      _ ≤ A * (2 + β * lam * Sg + 2 * β * K) := by rw [hS]; linarith
      _ ≤ A * ((1 - δ) * (2 + β * Sg)) := mul_le_mul_of_nonneg_left key A0
      _ = _ := by rw [hS]; ring
  · -- small weights: the overlap
    have o : |∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z'| ≤ A * (2 * (1 - ε)) := by
      rcases A0.eq_or_lt with hA | hA
      · have b0 : g₁ = fun _ => 0 := funext fun z => by
          have := b1 z; rw [← hA] at this; exact abs_nonpos_iff.mp this
        rw [b0, ← hA]; simp
      have := ovl z z' (by linarith) (by linarith) (fun z => A⁻¹ * g₁ z) (m1.const_mul _) fun z => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hA), inv_mul_le_iff₀ hA, mul_one]; exact b1 z
      rwa [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hA), inv_mul_le_iff₀ hA] at this
    have key : 2 * (1 - ε) + β * lam * Sg + 2 * β * K ≤ (1 - δ) * (2 + β * Sg) := by
      have v := mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ β * Sg)
      have p : 0 ≤ (1 - lam) * (β * Sg) := by positivity
      nlinarith
    calc _ ≤ _ := t
      _ ≤ A * (2 * (1 - ε) + β * lam * Sg + 2 * β * K) := by rw [hS]; linarith
      _ ≤ A * ((1 - δ) * (2 + β * Sg)) := mul_le_mul_of_nonneg_left key A0
      _ = _ := by rw [hS]; ring

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : E → E} {γ : ℝ} {V : E × E → ℝ} {θ κ K : ℝ} {n₀ : ℕ}

/-- Unit time reduces the weight by the factor `exp (-κ)`, up to a constant. -/
theorem unit_time (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E) :
    Ex s γ n (fun z => exp (θ * V z)) n z ≤ exp (-κ) * exp (θ * V z) + K / κ := by
  obtain ⟨q0, -⟩ := F.rate hn
  have n0 := F.pos hn
  refine (F.Ex_weight hn n z).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) le_rfl)
  calc (1 - κ / n) ^ n ≤ exp (-(κ / n)) ^ n := by
        gcongr; linarith [add_one_le_exp (-(κ / n))]
    _ = exp (-κ) := by rw [← exp_natCast_mul]; congr 1; field_simp

variable (E) in
/-- **Contraction after unit time**, with constants from the family. -/
theorem contraction {c : Con} (hc : c.Ok) (hγ : 0 < γ) (h0 : 0 < θ) (h1 : θ ≤ c.θ₀) : ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∀ n₀, Foster s γ V θ (c.κ θ) (c.K θ) n₀ → ∀ n ≥ n₀, ∀ (f : E × E → ℝ) (A : ℝ),
      0 ≤ A → Measurable f → (∀ z z', |f z - f z'| ≤ A * (2 + β * exp (θ * V z) + β * exp (θ * V z'))) →
      ∀ z z', |Ex s γ n f n z - Ex s γ n f n z'| ≤ (1 - δ) * A * (2 + β * exp (θ * V z) + β * exp (θ * V z')) := by
  have κ0 := (hc.κ0 θ h0 h1).1
  have l0 : 0 ≤ exp (-c.κ θ) := (exp_pos _).le
  have l1 : exp (-c.κ θ) < 1 := exp_lt_one_iff.mpr (by linarith)
  obtain ⟨K₁, hK⟩ : ∃ K₁, K₁ = c.K θ / c.κ θ + 1 := ⟨_, rfl⟩
  have K1 : 0 < K₁ := by have := div_nonneg (hc.K0 θ h0 h1) κ0.le; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * K₁ / (1 - exp (-c.κ θ)) + 1 := ⟨_, rfl⟩
  have R0 : 0 < R := by
    have : 0 < 1 - exp (-c.κ θ) := by linarith
    rw [hR]; positivity
  obtain ⟨ε, ε0, -, hε⟩ := overlap E hc hγ h0 h1 (log R / θ)
  obtain ⟨β0, δ0, δ1⟩ := const_pos l1 l0 K1 ε0
  refine ⟨betaC K₁ ε, deltaC (exp (-c.κ θ)) K₁ ε, β0, δ0, δ1, ?_⟩
  intro s V h n₀ F n hn f A A0 mf hf z z'
  have mp := fun z => F.measurable_pth' n z n
  have : ∀ z, IsProbabilityMeasure ((PN E).map (pth s γ (1 / n) z n)) := fun z =>
    (Measure.isProbabilityMeasure_map_iff (mp z).aemeasurable).mpr inferInstance
  have tr : ∀ (g : E × E → ℝ), Measurable g → ∀ z, ∫ y, g y ∂(PN E).map (pth s γ (1 / n) z n) = Ex s γ n g n z :=
    fun g mg z => integral_map (mp z).aemeasurable mg.aestronglyMeasurable
  have mW := F.gr_weight.1
  have lev : ∀ z, exp (θ * V z) ≤ R → V z ≤ log R / θ := fun z hz => by
    rwa [le_div_iff₀' h0, le_log_iff_exp_le R0]
  have := contract (T := fun z => (PN E).map (pth s γ (1 / n) z n)) (W := fun z => exp (θ * V z)) (R := R) F.one_le l0 l1 K1 ε0
    (fun z => ⟨(integrable_map_measure mW.aestronglyMeasurable (mp z).aemeasurable).mpr (F.integrable hn F.gr_weight z n), by
      rw [tr _ mW]; have := unit_time F hn z; linarith⟩) hR.ge
    (fun z z' hz hz' g mg hg => by
      rw [tr g mg, tr g mg]; exact hε s V h n₀ F n hn z z' (lev z hz) (lev z' hz') g mg hg) A0 mf hf z z'
  rwa [tr f mf, tr f mf] at this

variable (E) in
/-- **Geometric decay**, with constants from the family. -/
theorem decay {c : Con} (hc : c.Ok) (hγ : 0 < γ) (h0 : 0 < θ) (h1 : θ ≤ c.θ₀) : ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∀ n₀, Foster s γ V θ (c.κ θ) (c.K θ) n₀ → ∀ n ≥ n₀, ∀ (A : ℝ) (g : E × E → ℝ),
      Gr V θ A g → ∀ m z, |Ex s γ n g m z - avg s γ n g| ≤ C * A * ρ ^ (m / n) * exp (θ * V z) := by
  obtain ⟨β, δ, β0, δ0, δ1, hd⟩ := contraction E hc hγ h0 h1
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + c.K θ / c.κ θ := ⟨_, rfl⟩
  have B0 : 0 < B := by have := div_nonneg (hc.K0 θ h0 h1) (hc.κ0 θ h0 h1).1.le; linarith
  refine ⟨B / β * (2 + β * B + β), 1 - δ, by positivity, by linarith, by linarith, ?_⟩
  intro s V h n₀ F n hn A g hg
  have A0 := hg.nonneg
  have n0 : 0 < n := by have := F.n2; omega
  have ρ0 : 0 ≤ 1 - δ := by linarith
  obtain ⟨W, hW⟩ : ∃ W : E × E → ℝ, W = fun z => exp (θ * V z) := ⟨_, rfl⟩
  have W1 : ∀ z, 1 ≤ W z := fun z => by rw [hW]; exact F.one_le z
  have gW : Gr V θ 1 W := by rw [hW]; exact F.gr_weight
  have gm := fun m => F.Ex_le hn hg m
  rw [← hB] at gm
  -- the weighted oscillation decays
  have osc : ∀ j r, ∀ z z', |Ex s γ n g (j * n + r) z - Ex s γ n g (j * n + r) z'| ≤
      ((1 - δ) ^ j * (A * B / β)) * (2 + β * W z + β * W z') := by
    intro j r
    induction j with
    | zero =>
      intro z z'
      rw [zero_mul, zero_add, pow_zero, one_mul]
      refine (abs_sub _ _).trans ((add_le_add ((gm r).2 z) ((gm r).2 z')).trans ?_)
      have e : A * B / β * (2 + β * W z + β * W z') = A * B / β * 2 + (A * B * W z + A * B * W z') := by
        field_simp; ring
      rw [e, hW]
      have : 0 ≤ A * B / β * 2 := by positivity
      linarith
    | succ j ih =>
      have e : ∀ z, Ex s γ n g ((j + 1) * n + r) z = Ex s γ n (Ex s γ n g (j * n + r)) n z := fun z => by
        rw [← F.semigroup hn hg]; congr 1; ring
      intro z z'
      rw [e, e]
      have := hd s V h n₀ F n hn (Ex s γ n g (j * n + r)) ((1 - δ) ^ j * (A * B / β)) (by positivity)
        (gm _).1 (by rw [hW] at ih; exact ih) z z'
      rw [hW]
      refine this.trans (le_of_eq ?_)
      rw [pow_succ]; ring
  have osc' : ∀ m z z', |Ex s γ n g m z - Ex s γ n g m z'| ≤
      ((1 - δ) ^ (m / n) * (A * B / β)) * (2 + β * W z + β * W z') := fun m z z' => by
    have := osc (m / n) (m % n) z z'
    rwa [Nat.div_add_mod' m n] at this
  -- later expectations stay close to the present one
  have cau : ∀ m l z, |Ex s γ n g (l + m) z - Ex s γ n g m z| ≤
      (1 - δ) ^ (m / n) * (A * B / β) * (2 + β * (B * W z) + β * W z) := by
    intro m l z
    rw [F.semigroup hn hg]
    have e := F.Ex_sub hn (gm m) (F.gr_const (Ex s γ n g m z)) l z
    rw [ChainDecay.Ex_const] at e
    rw [← e]
    have q0 : 0 ≤ (1 - δ) ^ (m / n) * (A * B / β) := by positivity
    have om := osc' m
    generalize (1 - δ) ^ (m / n) * (A * B / β) = q at q0 om ⊢
    have i1 := F.integrable hn gW z l
    have i2 : Integrable (fun o => q * (2 + β * W (pth s γ (1 / n) z l o) + β * W z)) (PN E) :=
      ((((integrable_const 2).add (i1.const_mul β))).add (integrable_const _)).const_mul q
    calc _ ≤ ∫ o, q * (2 + β * W (pth s γ (1 / n) z l o) + β * W z) ∂PN E :=
          norm_integral_le_of_norm_le (μ := PN E)
            (f := fun o => Ex s γ n g m (pth s γ (1 / n) z l o) - Ex s γ n g m z) i2 (.of_forall fun o => om _ _)
      _ = q * (2 + β * Ex s γ n W l z + β * W z) := by
          have j1 : Integrable (fun o => 2 + β * W (pth s γ (1 / n) z l o)) (PN E) :=
            (integrable_const 2).add (i1.const_mul β)
          rw [integral_const_mul, integral_add j1 (integrable_const _),
            integral_add (integrable_const 2) (i1.const_mul β), integral_const_mul]
          simp [Ex]
      _ ≤ _ := by
          have := (F.Ex_le hn gW l).2 z
          rw [← hB, one_mul] at this
          have := (le_abs_self _).trans this
          have w : exp (θ * V z) = W z := by rw [hW]
          rw [w] at this
          gcongr
  -- the expectations converge, to the same limit from every start
  have ten : ∀ D, Tendsto (fun m : ℕ => (1 - δ) ^ (m / n) * (A * B / β) * D) atTop (𝓝 0) := fun D => by
    have t1 : Tendsto (fun m : ℕ => m / n) atTop atTop := Nat.tendsto_div_const_atTop n0.ne'
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 (by linarith)).comp t1).mul_const (A * B / β)).mul_const D
    simpa using this
  have cs' : CauchySeq fun m => Ex s γ n g m 0 := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((ten _).eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun m hm => ?_⟩
    have := cau N (m - N) 0
    rw [Nat.sub_add_cancel hm] at this
    rw [Real.dist_eq]; exact this.trans_lt hN
  have lim0 : Tendsto (fun m => Ex s γ n g m 0) atTop (𝓝 (avg s γ n g)) := cs'.tendsto_limUnder
  intro m z
  have lim : Tendsto (fun m => Ex s γ n g m z) atTop (𝓝 (avg s γ n g)) := by
    have := (squeeze_zero_norm (fun m => osc' m z 0) (ten _)).add lim0
    simpa using this
  have c0 : |avg s γ n g - Ex s γ n g m z| ≤ (1 - δ) ^ (m / n) * (A * B / β) * (2 + β * (B * W z) + β * W z) :=
    le_of_tendsto (((lim.comp (tendsto_add_atTop_nat m)).sub_const _).abs) (.of_forall fun l => cau m l z)
  have q0 : 0 ≤ (1 - δ) ^ (m / n) * (A * B / β) := by positivity
  have w : exp (θ * V z) = W z := by rw [hW]
  rw [w, abs_sub_comm]
  calc _ ≤ _ := c0
    _ ≤ (1 - δ) ^ (m / n) * (A * B / β) * ((2 + β * B + β) * W z) := by
        refine mul_le_mul_of_nonneg_left ?_ q0
        linarith [W1 z]
    _ = _ := by ring

end RTS.MdlDecHarris
