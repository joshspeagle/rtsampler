import RTS.Adjusted.NoisyTests.SequentialChain

/-!
# Sequential rules on normal terms (paper: `prop:f-batch-tests`, part (ii))

The terms at the pair `z` are independent `N(Λ z, v z)` variables with `v z ≥ σ₁² |x' - x|²`, one datum-gradient each. The
divergence of two such laws is `(w - w')² / (2v)`, so `SeqChain.any_terms` applies. All measurability follows from the joint
measurability of the decisions in the pair, the randomization and the terms.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real InformationTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.SeqGauss

open TestChain AnyProposal SeqRule SeqPair SeqChain

/-- `KL(N(w, v) | N(w', v)) = (w - w')² / (2v)`. -/
theorem klDiv_gaussian {v : ℝ≥0} (hv : v ≠ 0) (w w' : ℝ) :
    klDiv (gaussianReal w v) (gaussianReal w' v) = ENNReal.ofReal ((w - w') ^ 2 / (2 * v)) := by
  have v0 : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  let l : ℝ → ℝ := fun y => (w - w') / v * (y - (w + w') / 2)
  have ml : Measurable l := by unfold l; fun_prop
  have pt : ∀ y, gaussianPDF w v y = gaussianPDF w' v y * ENNReal.ofReal (exp (l y)) := fun y => by
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    have : exp (-(y - w) ^ 2 / (2 * v)) = exp (-(y - w') ^ 2 / (2 * v)) * exp (l y) := by
      rw [← exp_add]; congr 1; simp only [l]; field_simp; ring
    rw [gaussianPDFReal, gaussianPDFReal, this]; ring
  have e : gaussianReal w v = (gaussianReal w' v).withDensity fun y => ENNReal.ofReal (exp (l y)) := by
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
        ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    congr 1; funext y; exact pt y
  have ac : gaussianReal w v ≪ gaussianReal w' v :=
    (gaussianReal_absolutelyContinuous _ hv).trans (gaussianReal_absolutelyContinuous' _ hv)
  have h1 : llr (gaussianReal w v) (gaussianReal w' v) =ᵐ[gaussianReal w v] l := by
    refine ac.ae_le ?_
    have := Measure.rnDeriv_withDensity (gaussianReal w' v) (f := fun y => ENNReal.ofReal (exp (l y))) (by fun_prop)
    rw [← e] at this
    filter_upwards [this] with y hy
    rw [llr, hy, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  have i1 : Integrable (fun y : ℝ => y) (gaussianReal w v) := (memLp_id_gaussianReal 1).integrable le_rfl
  have il : Integrable l (gaussianReal w v) := (i1.sub (integrable_const _)).const_mul _
  have ii : ∫ y, l y ∂gaussianReal w v = (w - w') ^ 2 / (2 * v) := by
    simp only [l]
    rw [integral_const_mul, integral_sub i1 (integrable_const _), integral_id_gaussianReal, integral_const, probReal_univ,
        one_smul]
    field_simp; ring
  rw [klDiv_of_ac_of_integrable ac ((integrable_congr h1).mpr il), integral_congr_ae h1, ii, probReal_univ, probReal_univ,
    add_sub_cancel_right]

/-! ### Measurability -/

variable {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]

/-- The normal terms are `w + √v ξ_k` with standard normal `ξ_k`. -/
theorem run_gaussian (w : ℝ) (v : ℝ≥0) : run ν (gaussianReal w v) =
    (run ν (gaussianReal 0 1)).map fun ω : U × (ℕ → ℝ) => (ω.1, fun k => w + √(v : ℝ) * ω.2 k) := by
  have e : gaussianReal w v = (gaussianReal 0 1).map fun ξ => w + √(v : ℝ) * ξ := by
    have c : (fun ξ : ℝ => w + √(v : ℝ) * ξ) = (fun y : ℝ => w + y) ∘ fun y : ℝ => √(v : ℝ) * y := rfl
    have m1 : Measurable fun y : ℝ => w + y := by fun_prop
    have m2 : Measurable fun y : ℝ => √(v : ℝ) * y := by fun_prop
    rw [c, ← Measure.map_map m1 m2, gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  have m : Measurable fun ξ : ℝ => w + √(v : ℝ) * ξ := by fun_prop
  have h : (fun ω : U × (ℕ → ℝ) => (ω.1, fun k => w + √(v : ℝ) * ω.2 k)) = Prod.map id fun x (k : ℕ) => w + √(v : ℝ) * x k := rfl
  have p := Measure.infinitePi_map_pi (μ := fun _ : ℕ => gaussianReal 0 1) (f := fun _ ξ => w + √(v : ℝ) * ξ) fun _ => m
  have : IsProbabilityMeasure ((gaussianReal 0 1).map fun ξ => w + √(v : ℝ) * ξ) := e ▸ inferInstance
  have q : (Measure.infinitePi fun _ : ℕ => gaussianReal w v) = Measure.infinitePi fun _ : ℕ => (gaussianReal 0 1).map fun ξ =>
      w + √(v : ℝ) * ξ := by simp only [e]
  rw [h, run, run, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, p, q]

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- The decisions depend on the pair, the randomization and the terms in a jointly measurable way. -/
def Joint (R : Z → Rule U Y) : Prop := ∀ n, Measurable fun p : Z × (U × (Fin n → Y)) => (R p.1).act n p.2

theorem measurable_run {m : Z → ℝ} {v : Z → ℝ≥0} (hm : Measurable m) (hv : Measurable v) {A : Z → Set (U × (ℕ → ℝ))}
    (hA : MeasurableSet {p : Z × (U × (ℕ → ℝ)) | p.2 ∈ A p.1}) : Measurable fun z => run ν (gaussianReal (m z) (v z)) (A z) := by
  have mf : Measurable fun p : Z × (U × (ℕ → ℝ)) => (p.1, (p.2.1, fun k => m p.1 + √(v p.1 : ℝ) * p.2.2 k)) := by fun_prop
  have h := measurable_measure_prodMk_left (ν := run ν (gaussianReal 0 1)) (hA.preimage mf)
  convert h using 2 with z
  have hz : MeasurableSet (A z) := hA.preimage measurable_prodMk_left
  rw [run_gaussian, Measure.map_apply (by fun_prop) hz]
  rfl

variable {R : Z → Rule U Y}

theorem Joint.act (hR : Joint R) (n : ℕ) (a : Act) : MeasurableSet {p : Z × (U × (ℕ → Y)) | (R p.1).act n (hist n p.2) = a} := by
  have h : Measurable fun p : Z × (U × (ℕ → Y)) => (p.1, hist n p.2) := by fun_prop
  exact ((hR n).comp h) (show MeasurableSet {a} from trivial)

theorem Joint.reach (hR : Joint R) (n : ℕ) : MeasurableSet {p : Z × (U × (ℕ → Y)) | p.2 ∈ (R p.1).reach n} := by
  have : {p : Z × (U × (ℕ → Y)) | p.2 ∈ (R p.1).reach n} = ⋂ k, ⋂ (_ : k < n), {p | (R p.1).act k (hist k p.2) = .next} := by
    ext p; simp [Rule.reach]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hR.act k _

theorem Joint.accepts (hR : Joint R) : MeasurableSet {p : Z × (U × (ℕ → Y)) | p.2 ∈ (R p.1).accepts} := by
  have : {p : Z × (U × (ℕ → Y)) | p.2 ∈ (R p.1).accepts} = ⋃ n,
      {p | p.2 ∈ (R p.1).reach n} ∩ {p | (R p.1).act n (hist n p.2) = .accept} := by
    ext p; simp [Rule.accepts, Rule.reach, and_comm]
  rw [this]
  exact MeasurableSet.iUnion fun n => (hR.reach n).inter (hR.act n _)

theorem Joint.measurable_prob {R : Z → Rule U ℝ} (hR : Joint R) {m : Z → ℝ} {v : Z → ℝ≥0} (hm : Measurable m)
    (hv : Measurable v) :
    Measurable fun z => (R z).prob ν (gaussianReal (m z) (v z)) := measurable_run hm hv hR.accepts

theorem Joint.measurable_terms {R : Z → Rule U ℝ} (hR : Joint R) {m : Z → ℝ} {v : Z → ℝ≥0} (hm : Measurable m)
    (hv : Measurable v) :
    Measurable fun z => (R z).terms ν (gaussianReal (m z) (v z)) := by
  simp only [Rule.terms_eq]
  exact Measurable.tsum fun n => measurable_run hm hv (hR.reach (n + 1))

/-! ### The theorem -/

/-- **One pair and its swap, normal terms.** A sequential rule that satisfies detailed balance at every log ratio draws, on
average over the pair and its swap, at least `v/4` terms per accepted move. -/
theorem pair_gaussian {v : ℝ≥0} (hv : v ≠ 0) (R : Rule U ℝ) (hb : ∀ w, Balanced R ν (fun w => gaussianReal w v) w) (w : ℝ) :
    ENNReal.ofReal v * (R.prob ν (gaussianReal w v) + R.prob ν (gaussianReal (-w) v) * ENNReal.ofReal (exp (-w))) ≤
      4 * (R.terms ν (gaussianReal w v) + R.terms ν (gaussianReal (-w) v) * ENNReal.ofReal (exp (-w))) :=
  pair (P := fun w => gaussianReal w v) (by positivity) (fun w w' => (klDiv_gaussian hv w w').le) R fun w' _ => hb w'

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The law of a term at the pair `z` when the log ratio is `w`. -/
noncomputable def normal (v : Eu × Eu → ℝ≥0) (z : Eu × Eu) (w : ℝ) : Measure ℝ := gaussianReal w (v z)

instance (v : Eu × Eu → ℝ≥0) (z : Eu × Eu) (w : ℝ) : IsProbabilityMeasure (normal v z w) := by unfold normal; infer_instance

/-- **`prop:f-batch-tests`(ii) for sequential rules**, for every proposal kernel `q` and every target `μ` on `ℝ^D`. At the pair `z = (x, x')` the rule
`R z` sees independent `N(Λ z, v z)` terms one at a time, `v z ≥ σ₁² |x' - x|²`, and decides after each of them whether to
accept, to reject or to draw the next one. It satisfies detailed balance at every log ratio. Then the chain is reversible, and
with the mean number `E N` of terms per proposal at stationarity the squared jumps add up to at most `4 E N / σ₁²`. The
coordinate that moves least has a squared jump `J ≤ 4 E N / (D σ₁²)`, and if its variance is one, an effective sample costs at
least `(4 - J) D σ₁² / 4 ≥ D σ₁² - E N` terms. -/
theorem sequential {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {T : Set (Eu × Eu)}
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hv : Measurable v) (hvs : ∀ z, v z.swap = v z)
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ v z) {R : Eu × Eu → Rule U ℝ} (hR : Joint R)
    (hRs : ∀ z, R z.swap = R z) (hb : ∀ z, v z ≠ 0 → ∀ w, Balanced (R z) ν (normal v z) w)
    (iN : meanTerms μ q T ν R (normal v) Λ ≠ ∞) :
    ∃ hA : Measurable (SeqChain.acc T ν R (normal v) Λ), (mh q _ hA).IsReversible μ ∧
    ENNReal.ofReal σ2 * ∑ i, ejump (mh q _ hA) μ i ≤ 4 * meanTerms μ q T ν R (normal v) Λ ∧
    ∀ i, (∀ j, ejump (mh q _ hA) μ i ≤ ejump (mh q _ hA) μ j) →
    ejump (mh q _ hA) μ i ≤ ENNReal.ofReal (4 * (meanTerms μ q T ν R (normal v) Λ).toReal / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      0 < (ejump (mh q _ hA) μ i).toReal ∧
      (4 - (ejump (mh q _ hA) μ i).toReal) * (D * σ2) / 4 ≤ avar * (meanTerms μ q T ν R (normal v) Λ).toReal ∧
        D * σ2 - (meanTerms μ q T ν R (normal v) Λ).toReal ≤ (4 - (ejump (mh q _ hA) μ i).toReal) * (D * σ2) / 4) :=
  ⟨_, any_terms hT hTs hΛ (v := fun z => (v z : ℝ)) (fun z => by rw [hvs]) σ0 hn (P := normal v)
    (fun z => by funext w; rw [normal, normal, hvs])
    (fun z h w w' => (klDiv_gaussian (by exact_mod_cast h) w w').le) hRs (hR.measurable_prob hΛ.measW hv)
    (hR.measurable_terms hΛ.measW hv) (fun z h w _ => hb z (by exact_mod_cast h) w) iN⟩

end RTS.SeqGauss
