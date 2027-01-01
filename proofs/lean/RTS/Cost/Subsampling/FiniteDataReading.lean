import RTS.Cost.Subsampling.GaussianPriorBound

/-!
# Reading a finite data set (paper: `prop:f-finite-data`)

A sampler reads data one at a time. It may choose the next datum from what it has read, read a datum again, or stop. All
unknowns are linear functions `⟪g j, x⟫` of one standard Gaussian vector `x`: the data are `⟪g j, x⟫` for `j : ι`, and the
target is `⟪f, x⟫`. `floor`: no estimate has a smaller mean squared error than the posterior variance given the data that were
read. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostFinite

variable {ι U : Type*} [DecidableEq ι]

/-! ### Runs that read data -/

/-- The values read in the first `n` steps, with zeros after them. In step `k + 1` the sampler reads the datum `pick k (u, a)`,
where `u` is its start with the auxiliary randomness and `a` holds the values read before, or nothing when `pick` returns
`none`. -/
def look (pick : ℕ → U × (ℕ → ℝ) → Option ι) (u : U) (y : ι → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => 0
  | k + 1 => Function.update (look pick u y k) k ((pick k (u, look pick u y k)).elim 0 y)

/-- The set of data read in the first `n` steps. -/
def seen (pick : ℕ → U × (ℕ → ℝ) → Option ι) (u : U) (y : ι → ℝ) (n : ℕ) : Finset ι :=
  (range n).biUnion fun k => (pick k (u, look pick u y k)).toFinset

variable {pick : ℕ → U × (ℕ → ℝ) → Option ι} {u : U}

omit [DecidableEq ι] in
theorem look_succ (y : ι → ℝ) (n : ℕ) : look pick u y (n + 1) =
    Function.update (look pick u y n) n ((pick n (u, look pick u y n)).elim 0 y) := rfl

theorem seen_succ (y : ι → ℝ) (n : ℕ) : seen pick u y (n + 1) = seen pick u y n ∪ (pick n (u, look pick u y n)).toFinset := by
  rw [seen, range_add_one, biUnion_insert, union_comm]; rfl

/-- The number of data read is at most the number of steps. -/
theorem card_seen (y : ι → ℝ) (n : ℕ) : (seen pick u y n).card ≤ n := by
  refine card_biUnion_le.trans ((sum_le_sum fun k _ => ?_).trans (by simp : ∑ _k ∈ range n, 1 ≤ n))
  cases pick k (u, look pick u y k) <;> simp

/-- A run does not change if data are changed that it does not read. -/
theorem look_congr {y y' : ι → ℝ} (n : ℕ) (h : ∀ j ∈ seen pick u y n, y j = y' j) :
    look pick u y n = look pick u y' n ∧ seen pick u y n = seen pick u y' n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [seen_succ] at h
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (mem_union_left _ hj)
    refine ⟨?_, ?_⟩
    · rw [look_succ, look_succ, ← h1]
      congr 1
      cases e : pick n (u, look pick u y n) with
      | none => rfl
      | some j => exact h j (mem_union_right _ (by rw [e]; simp))
    · rw [seen_succ, seen_succ, h2, h1]

/-- The data in `S`, with zeros outside. -/
def cut (S : Finset ι) (y : ι → ℝ) : ι → ℝ := fun j => if j ∈ S then y j else 0

theorem cut_univ [Fintype ι] (y : ι → ℝ) : cut univ y = y := by funext j; simp [cut]

theorem look_cut {S : Finset ι} {y : ι → ℝ} {n : ℕ} (h : seen pick u y n = S) :
    look pick u (cut S y) n = look pick u y n ∧ seen pick u (cut S y) n = S := by
  obtain ⟨h1, h2⟩ := look_congr (pick := pick) (u := u) (y := y) (y' := cut S y) n fun j hj => by rw [h] at hj; simp [cut, hj]
  exact ⟨h1.symm, h2 ▸ h⟩

theorem seen_cut {S : Finset ι} {y : ι → ℝ} {n : ℕ} : seen pick u (cut S y) n = S ↔ seen pick u y n = S := by
  refine ⟨fun h => ?_, fun h => (look_cut h).2⟩
  obtain ⟨-, h2⟩ := look_congr (pick := pick) (u := u) (y := cut S y) (y' := y) n fun j hj => by rw [h] at hj; simp [cut, hj]
  exact h2 ▸ h

/-! ### Measurability -/

theorem measurable_cases {α O β : Type*} [Countable O] [MeasurableSpace α] [MeasurableSpace β] {o : α → O}
    (ho : ∀ x, MeasurableSet {a | o a = x}) {F : O → α → β} (hF : ∀ x, Measurable (F x)) : Measurable fun a => F (o a) a := by
  intro B hB
  have : (fun a => F (o a) a) ⁻¹' B = ⋃ x, {a | o a = x} ∩ F x ⁻¹' B := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨o a, rfl, h⟩, fun ⟨x, h1, h2⟩ => h1 ▸ h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun x => (ho x).inter (hF x hB)

variable [Fintype ι] [MeasurableSpace U]

omit [DecidableEq ι] in
theorem measurable_look (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ) :
    Measurable fun q : U × (ι → ℝ) => look pick q.1 q.2 n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun q : U × (ι → ℝ) => (pick n (q.1, look pick q.1 q.2 n)).elim 0 q.2 := by
      refine measurable_cases (o := fun q : U × (ι → ℝ) => pick n (q.1, look pick q.1 q.2 n)) (F := fun o q => o.elim 0 q.2)
        (fun x => ?_) fun x => ?_
      · exact (measurable_fst.prodMk ih) (mp n x)
      · cases x with
        | none => exact measurable_const
        | some j => exact (measurable_pi_apply j).comp measurable_snd
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = n
    · subst hj; simpa [look] using h1
    · simpa [look, hj, Function.comp_def] using (measurable_pi_apply j).comp ih

theorem measurable_seen (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ) (S : Finset ι) :
    MeasurableSet {q : U × (ι → ℝ) | seen pick q.1 q.2 n = S} := by
  have h : ∀ j, MeasurableSet {q : U × (ι → ℝ) | j ∈ seen pick q.1 q.2 n} := fun j => by
    have : {q : U × (ι → ℝ) | j ∈ seen pick q.1 q.2 n} =
        ⋃ k ∈ range n, (fun q : U × (ι → ℝ) => (q.1, look pick q.1 q.2 k)) ⁻¹' {q | pick k q = some j} := by
      ext q; simp [seen]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ => (measurable_fst.prodMk (measurable_look mp k)) (mp k (some j))
  have : {q : U × (ι → ℝ) | seen pick q.1 q.2 n = S} =
      ⋂ j, if j ∈ S then {q : U × (ι → ℝ) | j ∈ seen pick q.1 q.2 n} else {q : U × (ι → ℝ) | j ∈ seen pick q.1 q.2 n}ᶜ := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ S <;> simp [hj]
  rw [this]
  exact MeasurableSet.iInter fun j => by split_ifs; exacts [h j, (h j).compl]

/-! ### Gaussian vectors -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem gauss_sq (a : ℝ) (r : F) : ∫⁻ x, ENNReal.ofReal ((a - ⟪r, x⟫) ^ 2) ∂stdGaussian F = ENNReal.ofReal (a ^ 2 + ‖r‖ ^ 2) :=
    by
  have h : MemLp (fun x : F => ⟪r, x⟫) 2 (stdGaussian F) := (IsGaussian.memLp_two_id (μ := stdGaussian F)).const_inner r
  have h0 : ∫ x : F, ⟪r, x⟫ ∂stdGaussian F = 0 := by simpa using integral_strongDual_stdGaussian (innerSL ℝ r)
  have hv : Var[fun x : F => ⟪r, x⟫; stdGaussian F] = ‖r‖ ^ 2 := by
    have := variance_dual_stdGaussian (innerSL ℝ r)
    rw [innerSL_apply_norm] at this
    exact this
  have h2 : MemLp (fun x : F => a - ⟪r, x⟫) 2 (stdGaussian F) := (memLp_const a).sub h
  rw [← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (.of_forall fun x => sq_nonneg _)]
  congr 1
  have e : ∀ x : F, (a - ⟪r, x⟫) ^ 2 = (a ^ 2 - 2 * a * ⟪r, x⟫) + ⟪r, x⟫ ^ 2 := fun x => by ring
  have j1 : Integrable (fun x : F => 2 * a * ⟪r, x⟫) (stdGaussian F) := (h.integrable one_le_two).const_mul _
  have j2 : Integrable (fun x : F => a ^ 2 - 2 * a * ⟪r, x⟫) (stdGaussian F) := (integrable_const _).sub j1
  simp only [e]
  rw [integral_add j2 h.integrable_sq, integral_sub (integrable_const _) j1, integral_const_mul, h0]
  rw [variance_eq_sub h] at hv
  simp only [Pi.pow_apply, h0] at hv
  simp; linarith

/-- The values `⟪g j, x⟫` with `j ∈ S` are independent of `⟪r, x⟫` if `r` is orthogonal to these `g j`. -/
theorem indep_cut (g : ι → F) (S : Finset ι) {r : F} (hr : ∀ j ∈ S, ⟪g j, r⟫ = 0) :
    IndepFun (fun x : F => cut S fun j => ⟪g j, x⟫) (fun x : F => ⟪r, x⟫) (stdGaussian F) := by
  let L1 : F →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun j => if j ∈ S then innerSL ℝ (g j) else 0
  have e1 : (fun x : F => cut S fun j => ⟪g j, x⟫) = fun x => L1 x := by
    funext x j
    simp only [cut, L1, ContinuousLinearMap.coe_pi']
    split_ifs <;> simp
  have hG : HasGaussianLaw (fun x : F => (L1 x, innerSL ℝ r x)) (stdGaussian F) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian F)).map_fun (L1.prod (innerSL ℝ r))
  rw [e1]
  refine hG.indepFun_of_covariance_strongDual fun M1 M2 => ?_
  let p : F := ∑ j, M1 (Pi.single j 1) • (if j ∈ S then g j else 0)
  have a1 : (M1 ∘ fun x => L1 x) = fun x : F => ⟪p, x⟫ := by
    funext x
    have : L1 x = ∑ j, (L1 x j) • (Pi.single j (1:ℝ) : ι → ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [Function.comp_apply, this, _root_.map_sum, sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_smul_left, mul_comm]
    congr 1
    simp only [L1, ContinuousLinearMap.coe_pi']
    split_ifs <;> simp
  have a2 : (M2 ∘ fun x => innerSL ℝ r x) = fun x : F => ⟪M2 1 • r, x⟫ := by
    funext x
    have : innerSL ℝ r x = (innerSL ℝ r x) • (1:ℝ) := by simp
    rw [Function.comp_apply, this, map_smul, smul_eq_mul, real_inner_smul_left, mul_comm]; rfl
  rw [a1, a2, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  change ⟪p, M2 1 • r⟫ = 0
  rw [sum_inner]
  refine sum_eq_zero fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  split_ifs with h
  · rw [hr j h]; ring
  · simp

theorem measurable_data (g : ι → F) : Measurable fun x : F => fun j => ⟪g j, x⟫ := by fun_prop

/-- Integration over the target given the data in `S`. -/
theorem split_law (g : ι → F) (S : Finset ι) {r : F} (hr : ∀ j ∈ S, ⟪g j, r⟫ = 0) {Φ : (ι → ℝ) → ℝ → ℝ≥0∞}
    (hΦ : Measurable fun q : (ι → ℝ) × ℝ => Φ q.1 q.2) :
    ∫⁻ x : F, Φ (cut S fun j => ⟪g j, x⟫) ⟪r, x⟫ ∂stdGaussian F =
      ∫⁻ x : F, ∫⁻ z : F, Φ (cut S fun j => ⟪g j, x⟫) ⟪r, z⟫ ∂stdGaussian F ∂stdGaussian F := by
  have m1 : Measurable fun x : F => cut S fun j => ⟪g j, x⟫ := by
    refine measurable_pi_iff.mpr fun j => ?_
    unfold cut; split_ifs <;> fun_prop
  have m2 : Measurable fun x : F => ⟪r, x⟫ := by fun_prop
  have h := (indep_cut g S hr).map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable
  have a : ∫⁻ x : F, Φ (cut S fun j => ⟪g j, x⟫) ⟪r, x⟫ ∂stdGaussian F =
      ∫⁻ q, Φ q.1 q.2 ∂(stdGaussian F).map fun x : F => (cut S fun j => ⟪g j, x⟫, ⟪r, x⟫) :=
          (lintegral_map hΦ (m1.prodMk m2)).symm
  rw [a, h, lintegral_prod _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_right' m1]
  refine lintegral_congr fun x => ?_
  exact lintegral_map (hΦ.comp (measurable_const.prodMk measurable_id)) m2

/-! ### The bound -/

/-- What is left of `f` after a combination of the data in `S`. -/
def rest (g : ι → F) (f : F) (c : Finset ι → ι → ℝ) (S : Finset ι) : F := f - ∑ i ∈ S, c S i • g i

variable {g : ι → F} {f : F} {c : Finset ι → ι → ℝ} {μ : Measure U} [IsProbabilityMeasure μ]

omit [Fintype ι] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem target_eq (S : Finset ι) (x : F) : ⟪f, x⟫ = ∑ i ∈ S, c S i * cut S (fun j => ⟪g j, x⟫) i + ⟪rest g f c S, x⟫ := by
  rw [rest, inner_sub_left, sum_inner]
  have : ∑ i ∈ S, c S i * cut S (fun j => ⟪g j, x⟫) i = ∑ i ∈ S, ⟪c S i • g i, x⟫ :=
    sum_congr rfl fun i hi => by rw [cut, if_pos hi, real_inner_smul_left]
  rw [this]; ring

/-- The mean squared error of any estimate `T` of `⟪f, x⟫` is at least the mean of the residual variance `‖rest S‖²` over the
sets `S` of data that the run reads. -/
theorem floor (hc : ∀ S, ∀ j ∈ S, ⟪g j, rest g f c S⟫ = 0) (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ)
    {T : U × (ℕ → ℝ) → ℝ} (mT : Measurable T) :
    ∫⁻ q : U × F, ENNReal.ofReal (‖rest g f c (seen pick q.1 (fun j => ⟪g j, q.2⟫) n)‖ ^ 2) ∂μ.prod (stdGaussian F) ≤
      ∫⁻ q : U × F, ENNReal.ofReal ((T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) - ⟪f, q.2⟫) ^ 2) ∂μ.prod (stdGaussian F) :=
          by
  classical
  have mY : Measurable fun q : U × F => (q.1, fun j => ⟪g j, q.2⟫) :=
      measurable_fst.prodMk ((measurable_data g).comp measurable_snd)
  have mA : ∀ S, MeasurableSet {q : U × F | seen pick q.1 (fun j => ⟪g j, q.2⟫) n = S} := fun S => mY (measurable_seen mp n S)
  -- split over the set that is read
  have part : ∀ h : U × F → ℝ≥0∞, Measurable h → ∫⁻ q, h q ∂μ.prod (stdGaussian F) =
      ∑ S, ∫⁻ q, {q : U × F | seen pick q.1 (fun j => ⟪g j, q.2⟫) n = S}.indicator h q ∂μ.prod (stdGaussian F) := fun h mh => by
    rw [← lintegral_finsetSum _ fun S _ => mh.indicator (mA S)]
    refine lintegral_congr fun q => ?_
    rw [Finset.sum_eq_single (seen pick q.1 (fun j => ⟪g j, q.2⟫) n)]
    · rw [Set.indicator_of_mem]; rfl
    · intro S _ hS
      refine Set.indicator_of_notMem (fun h => ?_) _
      exact hS (Eq.symm h)
    · intro h; exact absurd (mem_univ _) h
  have mV : Measurable fun q : U × F => ENNReal.ofReal (‖rest g f c (seen pick q.1 (fun j => ⟪g j, q.2⟫) n)‖ ^ 2) :=
    measurable_cases (o := fun q : U × F => seen pick q.1 (fun j => ⟪g j, q.2⟫) n)
        (F := fun S _ => ENNReal.ofReal (‖rest g f c S‖ ^ 2)) mA
      fun _ => measurable_const
  have mL : Measurable fun q : U × (ι → ℝ) => T (q.1, look pick q.1 q.2 n) :=
      mT.comp (measurable_fst.prodMk (measurable_look mp n))
  have mE : Measurable fun q : U × F => ENNReal.ofReal ((T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) - ⟪f, q.2⟫) ^ 2) := by
    refine (((mL.comp mY).sub ?_).pow_const 2).ennreal_ofReal
    fun_prop
  rw [part _ mV, part _ mE]
  refine sum_le_sum fun S _ => ?_
  rw [lintegral_prod _ (mV.indicator (mA S)).aemeasurable, lintegral_prod _ (mE.indicator (mA S)).aemeasurable]
  refine lintegral_mono fun u => ?_
  -- a fixed start `u` and a fixed set `S`
  let Φ : (ι → ℝ) → ℝ → ℝ≥0∞ := fun y z => {y : ι → ℝ | seen pick u y n = S}.indicator
    (fun y => ENNReal.ofReal ((T (u, look pick u y n) - ∑ i ∈ S, c S i * y i - z) ^ 2)) y
  have mS : MeasurableSet {y : ι → ℝ | seen pick u y n = S} := measurable_prodMk_left (x := u) (measurable_seen mp n S)
  have mΦ : Measurable fun q : (ι → ℝ) × ℝ => Φ q.1 q.2 := by
    have : (fun q : (ι → ℝ) × ℝ => Φ q.1 q.2) = (Prod.fst ⁻¹' {y : ι → ℝ | seen pick u y n = S}).indicator
        fun q => ENNReal.ofReal ((T (u, look pick u q.1 n) - ∑ i ∈ S, c S i * q.1 i - q.2) ^ 2) := by
      funext q; simp only [Φ, Set.indicator, Set.mem_preimage]
    rw [this]
    refine Measurable.indicator ?_ (measurable_fst mS)
    have m1 : Measurable fun q : (ι → ℝ) × ℝ => T (u, look pick u q.1 n) := mL.comp (measurable_const.prodMk measurable_fst)
    have m2 : Measurable fun q : (ι → ℝ) × ℝ => ∑ i ∈ S, c S i * q.1 i := by fun_prop
    exact (((m1.sub m2).sub measurable_snd).pow_const 2).ennreal_ofReal
  have e1 : ∀ x : F, {q : U × F | seen pick q.1 (fun j => ⟪g j, q.2⟫) n = S}.indicator
      (fun q => ENNReal.ofReal ((T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) - ⟪f, q.2⟫) ^ 2)) (u, x) =
      Φ (cut S fun j => ⟪g j, x⟫) ⟪rest g f c S, x⟫ := fun x => by
    by_cases h : seen pick u (fun j => ⟪g j, x⟫) n = S
    · have h' := look_cut h
      rw [Set.indicator_of_mem (by exact h)]
      simp only [Φ]
      rw [Set.indicator_of_mem (by exact h'.2), h'.1]
      congr 2
      rw [target_eq (g := g) (f := f) (c := c) S x]; ring
    · rw [Set.indicator_of_notMem (by exact h)]
      simp only [Φ]
      rw [Set.indicator_of_notMem (by exact fun h' => h (seen_cut.mp h'))]
  have e2 : ∀ x : F, {q : U × F | seen pick q.1 (fun j => ⟪g j, q.2⟫) n = S}.indicator
      (fun q => ENNReal.ofReal (‖rest g f c (seen pick q.1 (fun j => ⟪g j, q.2⟫) n)‖ ^ 2)) (u, x) ≤
      ∫⁻ z : F, Φ (cut S fun j => ⟪g j, x⟫) ⟪rest g f c S, z⟫ ∂stdGaussian F := fun x => by
    by_cases h : seen pick u (fun j => ⟪g j, x⟫) n = S
    · have h' := look_cut h
      rw [Set.indicator_of_mem (by exact h)]
      simp only [Φ, h]
      have : ∀ z : F, {y : ι → ℝ | seen pick u y n = S}.indicator (fun y => ENNReal.ofReal ((T (u, look pick u y n) -
          ∑ i ∈ S, c S i * y i - ⟪rest g f c S, z⟫) ^ 2)) (cut S fun j => ⟪g j, x⟫) =
              ENNReal.ofReal ((T (u, look pick u (cut S fun j => ⟪g j, x⟫) n) -
          ∑ i ∈ S, c S i * (cut S fun j => ⟪g j, x⟫) i - ⟪rest g f c S, z⟫) ^ 2) := fun z =>
              Set.indicator_of_mem (by exact h'.2) _
      simp only [this]
      rw [gauss_sq]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
    · rw [Set.indicator_of_notMem (by exact h)]; exact bot_le
  calc _ ≤ ∫⁻ x : F, ∫⁻ z : F, Φ (cut S fun j => ⟪g j, x⟫) ⟪rest g f c S, z⟫ ∂stdGaussian F ∂stdGaussian F := lintegral_mono e2
    _ = ∫⁻ x : F, Φ (cut S fun j => ⟪g j, x⟫) ⟪rest g f c S, x⟫ ∂stdGaussian F := (split_law g S (hc S) mΦ).symm
    _ = _ := lintegral_congr fun x => (e1 x).symm

/-- With all data the residual is independent of the run, so the error splits. -/
theorem split_all (hc : ∀ j, ⟪g j, rest g f c univ⟫ = 0) (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ)
    {T : U × (ℕ → ℝ) → ℝ} (mT : Measurable T) :
    ∫⁻ q : U × F, ENNReal.ofReal ((T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) - ⟪f, q.2⟫) ^ 2) ∂μ.prod (stdGaussian F) =
      ∫⁻ q : U × F, ENNReal.ofReal ((T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) - ∑ i, c univ i * ⟪g i, q.2⟫) ^ 2 +
        ‖rest g f c univ‖ ^ 2) ∂μ.prod (stdGaussian F) := by
  have mL : Measurable fun q : U × (ι → ℝ) => T (q.1, look pick q.1 q.2 n) :=
      mT.comp (measurable_fst.prodMk (measurable_look mp n))
  have mY : Measurable fun q : U × F => (q.1, fun j => ⟪g j, q.2⟫) :=
      measurable_fst.prodMk ((measurable_data g).comp measurable_snd)
  have m1 : Measurable fun q : U × F => T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) := mL.comp mY
  have mE : Measurable fun q : U × F => ENNReal.ofReal ((T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) - ⟪f, q.2⟫) ^ 2) :=
    ((m1.sub (by fun_prop)).pow_const 2).ennreal_ofReal
  have mR : Measurable fun q : U × F => ENNReal.ofReal ((T (q.1, look pick q.1 (fun j => ⟪g j, q.2⟫) n) - ∑ i, c univ i * ⟪g i,
      q.2⟫) ^ 2 +
      ‖rest g f c univ‖ ^ 2) := (((m1.sub (by fun_prop)).pow_const 2).add_const _).ennreal_ofReal
  rw [lintegral_prod _ mE.aemeasurable, lintegral_prod _ mR.aemeasurable]
  refine lintegral_congr fun u => ?_
  let Φ : (ι → ℝ) → ℝ → ℝ≥0∞ := fun y z => ENNReal.ofReal ((T (u, look pick u y n) - ∑ i, c univ i * y i - z) ^ 2)
  have mΦ : Measurable fun q : (ι → ℝ) × ℝ => Φ q.1 q.2 := by
    have h1 : Measurable fun q : (ι → ℝ) × ℝ => T (u, look pick u q.1 n) := mL.comp (measurable_const.prodMk measurable_fst)
    have h2 : Measurable fun q : (ι → ℝ) × ℝ => ∑ i, c univ i * q.1 i := by fun_prop
    exact (((h1.sub h2).sub measurable_snd).pow_const 2).ennreal_ofReal
  have s := split_law g univ (fun j _ => hc j) mΦ
  simp only [cut_univ] at s
  calc _ = ∫⁻ x : F, Φ (fun j => ⟪g j, x⟫) ⟪rest g f c univ, x⟫ ∂stdGaussian F := lintegral_congr fun x => by
        have := target_eq (g := g) (f := f) (c := c) univ x
        rw [cut_univ] at this
        simp only [Φ]
        rw [this]; congr 2; ring
    _ = _ := s
    _ = _ := lintegral_congr fun x => gauss_sq _ _

end RTS.CostFinite
