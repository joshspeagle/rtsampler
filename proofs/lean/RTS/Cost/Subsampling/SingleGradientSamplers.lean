import RTS.Cost.Subsampling.FiniteDataRegression

/-!
# Samplers that evaluate gradients of single data (paper: `prop:f-finite-data`)

Such a sampler chooses a datum `j` and a point `x` from its start, its auxiliary randomness and the earlier answers, and
receives `∇L_j(x) = (⟪a_j, x⟫ - y_j) / s² a_j`. The answer is a function of `x` and `y_j`, so the sampler can be run on the
values that a reader of the data sees. `gradient_floor`, `gradient_share` and `gradient_reads` transfer the bounds of
`CostPass`, and `one_pass` is the sampler that knows the mean of the posterior after one pass. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset RTS.CostFinite RTS.CostPass
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostGrad

variable {ι U A P : Type*} [DecidableEq ι]

/-- The answers to the first `n` questions. Question `k + 1` concerns the datum `who k (u, a)` at the point `pt k (u, a)`, where
`a` holds the earlier answers. Its answer is `G j x (y j)`, or `a₀` if `who` returns `none`. -/
def asks (who : ℕ → U × (ℕ → A) → Option ι) (pt : ℕ → U × (ℕ → A) → P) (G : ι → P → ℝ → A) (a₀ : A) (u : U) (y : ι → ℝ) : ℕ →
    (ℕ → A)
  | 0 => fun _ => a₀
  | k + 1 => Function.update (asks who pt G a₀ u y k) k
      ((who k (u, asks who pt G a₀ u y k)).elim a₀ fun j => G j (pt k (u, asks who pt G a₀ u y k)) (y j))

/-- The data that the first `n` questions concern. -/
def used (who : ℕ → U × (ℕ → A) → Option ι) (pt : ℕ → U × (ℕ → A) → P) (G : ι → P → ℝ → A) (a₀ : A) (u : U) (y : ι → ℝ) (n : ℕ) :
    Finset ι := (range n).biUnion fun k => (who k (u, asks who pt G a₀ u y k)).toFinset

/-- The answers computed from the values of the data. -/
def replay (who : ℕ → U × (ℕ → A) → Option ι) (pt : ℕ → U × (ℕ → A) → P) (G : ι → P → ℝ → A) (a₀ : A) : ℕ → U × (ℕ → ℝ) → (ℕ → A)
  | 0, _ => fun _ => a₀
  | k + 1, q => Function.update (replay who pt G a₀ k q) k
      ((who k (q.1, replay who pt G a₀ k q)).elim a₀ fun j => G j (pt k (q.1, replay who pt G a₀ k q)) (q.2 k))

/-- The rule that reads the data the sampler asks about. -/
def reader (who : ℕ → U × (ℕ → A) → Option ι) (pt : ℕ → U × (ℕ → A) → P) (G : ι → P → ℝ → A) (a₀ : A) : ℕ → U × (ℕ → ℝ) →
    Option ι :=
  fun k q => who k (q.1, replay who pt G a₀ k q)

variable {who : ℕ → U × (ℕ → A) → Option ι} {pt : ℕ → U × (ℕ → A) → P} {G : ι → P → ℝ → A} {a₀ : A} {u : U}

omit [DecidableEq ι] in
theorem replay_congr {v v' : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, v i = v' i) : replay who pt G a₀ n (u, v) =
    replay who pt G a₀ n (u, v') := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i hi => h i (hi.trans n.lt_succ_self)
    simp only [replay, this, h n n.lt_succ_self]

omit [DecidableEq ι] in
theorem replay_look (y : ι → ℝ) (n : ℕ) : replay who pt G a₀ n (u, look (reader who pt G a₀) u y n) = asks who pt G a₀ u y n :=
    by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : replay who pt G a₀ n (u, look (reader who pt G a₀) u y (n + 1)) = asks who pt G a₀ u y n := by
      rw [← ih]
      exact replay_congr n fun i hi => by rw [look_succ, Function.update_of_ne hi.ne]
    have h2 : look (reader who pt G a₀) u y (n + 1) n = (who n (u, asks who pt G a₀ u y n)).elim 0 y := by
      rw [look_succ, Function.update_self, reader, ih]
    simp only [replay, h1, h2, asks]
    congr 1
    cases who n (u, asks who pt G a₀ u y n) <;> rfl

theorem used_eq (y : ι → ℝ) (n : ℕ) : used who pt G a₀ u y n = seen (reader who pt G a₀) u y n := by
  simp only [used, seen]
  refine biUnion_congr rfl fun k _ => ?_
  rw [reader, replay_look]

/-! ### Measurability -/

variable [Fintype ι] [MeasurableSpace U] [MeasurableSpace A] [MeasurableSpace P]

omit [DecidableEq ι] in
theorem measurable_replay (mw : ∀ k o, MeasurableSet {q | who k q = o}) (mp : ∀ k, Measurable (pt k))
    (mG : ∀ j, Measurable fun q : P × ℝ => G j q.1 q.2) (n : ℕ) : Measurable (replay who pt G a₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have m1 : Measurable fun q : U × (ℕ → ℝ) => (q.1, replay who pt G a₀ n q) := measurable_fst.prodMk ih
    have m2 : Measurable fun q : U × (ℕ → ℝ) => (who n (q.1, replay who pt G a₀ n q)).elim a₀
        fun j => G j (pt n (q.1, replay who pt G a₀ n q)) (q.2 n) := by
      refine measurable_cases (o := fun q : U × (ℕ → ℝ) => who n (q.1, replay who pt G a₀ n q))
        (F := fun o q => o.elim a₀ fun j => G j (pt n (q.1, replay who pt G a₀ n q)) (q.2 n)) (fun x => m1 (mw n x)) fun x => ?_
      cases x with
      | none => exact measurable_const
      | some j => exact (mG j).comp (((mp n).comp m1).prodMk ((measurable_pi_apply n).comp measurable_snd))
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = n
    · subst hj; simpa [replay] using m2
    · simpa [replay, hj, Function.comp_def] using (measurable_pi_apply j).comp ih

omit [DecidableEq ι] in
theorem measurable_reader (mw : ∀ k o, MeasurableSet {q | who k q = o}) (mp : ∀ k, Measurable (pt k))
    (mG : ∀ j, Measurable fun q : P × ℝ => G j q.1 q.2) (k : ℕ) (o : Option ι) : MeasurableSet {q | reader who pt G a₀ k q =
        o} :=
  (measurable_fst.prodMk (measurable_replay mw mp mG k)) (mw k o)

/-! ### Linear regression -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure U} [IsProbabilityMeasure μ] {lam s : ℝ} {a : ι → E} {J : Finset ι → E → E}

/-- The gradient at `x` of `L_j(x) = (⟪a_j, x⟫ - y_j)² / (2 s²)`. -/
noncomputable def grad (s : ℝ) (a : ι → E) (j : ι) (x : E) (t : ℝ) : E := ((⟪a j, x⟫ - t) / s ^ 2) • a j

omit [DecidableEq ι] [Fintype ι] in
theorem measurable_grad (j : ι) : Measurable fun q : E × ℝ => grad s a j q.1 q.2 := by
  unfold grad
  have : Measurable fun q : E × ℝ => ⟪a j, q.1⟫ := by fun_prop
  exact ((this.sub measurable_snd).div_const _).smul_const _

omit [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasGradient (j : ι) (x : E) (t : ℝ) : HasFDerivAt (fun x : E => (⟪a j, x⟫ - t) ^ 2 / (2 * s ^ 2))
    (innerSL ℝ (grad s a j x t)) x := by
  have h1 : HasFDerivAt (fun x : E => ⟪a j, x⟫ - t) (innerSL ℝ (a j)) x := ((innerSL ℝ (a j)).hasFDerivAt).sub_const t
  have h2 := (h1.pow 2).mul_const (2 * s ^ 2)⁻¹
  simp only [← div_eq_mul_inv] at h2
  refine h2.congr_fderiv ?_
  ext v
  rw [grad]
  simp [real_inner_smul_left]
  ring

/-- `prop:f-finite-data`(i): the mean squared error of any estimate of `⟪w, θ⟫` that is computed from the start, auxiliary randomness
and `n` gradients of single data at points of the sampler's choice is at least the mean of `⟪w, H_S⁻¹ w⟫` over the set `S` of
data used. -/
theorem gradient_floor {who : ℕ → U × (ℕ → E) → Option ι} {pt : ℕ → U × (ℕ → E) → E}
    (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x)
    (mw : ∀ k o, MeasurableSet {q | who k q = o}) (mp : ∀ k, Measurable (pt k)) (n : ℕ) {T : U × (ℕ → E) → ℝ}
        (mT : Measurable T) (w : E) :
    ∫⁻ q : U × Space E ι, ENNReal.ofReal ⟪w, J (used who pt (grad s a) 0 q.1 (data lam s a q.2) n) w⟫ ∂μ.prod (stdGaussian _) ≤
      ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, asks who pt (grad s a) 0 q.1 (data lam s a q.2) n) - ⟪w, par lam q.2⟫) ^ 2)
        ∂μ.prod (stdGaussian _) := by
  have h := floor (μ := μ) l0 s0 hJ (measurable_reader (a₀ := 0) mw mp (measurable_grad (s := s) (a := a))) n
    (T := fun q => T (q.1, replay who pt (grad s a) 0 n q))
    (mT.comp (measurable_fst.prodMk (measurable_replay mw mp (measurable_grad (s := s) (a := a)) n))) w
  simpa only [replay_look, used_eq] using h

/-- `prop:f-finite-data`(ii) for gradients: an estimate as accurate as the mean of `k` independent draws from the posterior needs
gradients of data that carry, together with the prior, at least the share `k / (1 + k)` of the information along `w`. -/
theorem gradient_share {who : ℕ → U × (ℕ → E) → Option ι} {pt : ℕ → U × (ℕ → E) → E}
    (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x)
    (mw : ∀ k o, MeasurableSet {q | who k q = o}) (mp : ∀ k, Measurable (pt k)) (n : ℕ) {T : U × (ℕ → E) → ℝ}
        (mT : Measurable T) (w : E)
    {k : ℝ} (k0 : 0 < k)
    (h : ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, asks who pt (grad s a) 0 q.1 (data lam s a q.2) n) - ⟪w,
        post lam s a J q.2⟫) ^ 2)
      ∂μ.prod (stdGaussian _) ≤ ENNReal.ofReal (⟪w, J univ w⟫ / k)) :
    k / (1 + k) * ⟪w, J univ w⟫ ≤ lam * ‖J univ w‖ ^ 2 + ∑ j, (μ.prod (stdGaussian (Space E ι))).real
      {q | j ∈ used who pt (grad s a) 0 q.1 (data lam s a q.2) n} * (⟪a j, J univ w⟫ ^ 2 / s ^ 2) := by
  have h := share (μ := μ) l0 s0 hJ (measurable_reader (a₀ := 0) mw mp (measurable_grad (s := s) (a := a))) n
    (T := fun q => T (q.1, replay who pt (grad s a) 0 n q))
    (mT.comp (measurable_fst.prodMk (measurable_replay mw mp (measurable_grad (s := s) (a := a)) n))) w k0
    (by simpa only [replay_look] using h)
  simpa only [used_eq] using h

/-- The number of datum-gradients: if no datum carries more than `r` of the information `⟪w, H⁻¹ w⟫`, then `n` gradients satisfy
`n r ≥ k / (1 + k) ⟪w, H⁻¹ w⟫ - λ ‖H⁻¹ w‖²`. -/
theorem gradient_reads {who : ℕ → U × (ℕ → E) → Option ι} {pt : ℕ → U × (ℕ → E) → E}
    (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x)
    (mw : ∀ k o, MeasurableSet {q | who k q = o}) (mp : ∀ k, Measurable (pt k)) (n : ℕ) {T : U × (ℕ → E) → ℝ}
        (mT : Measurable T) (w : E)
    {k r : ℝ} (k0 : 0 < k) (r0 : 0 ≤ r) (hr : ∀ j, ⟪a j, J univ w⟫ ^ 2 / s ^ 2 ≤ r)
    (h : ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, asks who pt (grad s a) 0 q.1 (data lam s a q.2) n) - ⟪w,
        post lam s a J q.2⟫) ^ 2)
      ∂μ.prod (stdGaussian _) ≤ ENNReal.ofReal (⟪w, J univ w⟫ / k)) :
    k / (1 + k) * ⟪w, J univ w⟫ - lam * ‖J univ w‖ ^ 2 ≤ n * r :=
  reads (μ := μ) l0 s0 hJ (measurable_reader (a₀ := 0) mw mp (measurable_grad (s := s) (a := a))) n
    (T := fun q => T (q.1, replay who pt (grad s a) 0 n q))
    (mT.comp (measurable_fst.prodMk (measurable_replay mw mp (measurable_grad (s := s) (a := a)) n))) w k0 r0 hr
    (by simpa only [replay_look] using h)

/-- One mean with `N` data: `E = ℝ`, `a_j = 1`. `k` effective samples need `n ≥ (k N - λ s²) / (1 + k)` gradients. With a flat
prior this is `N k / (1 + k)`, half of the data for one effective sample. -/
theorem location {who : ℕ → U × (ℕ → ℝ) → Option ι} {pt : ℕ → U × (ℕ → ℝ) → ℝ} {J : Finset ι → ℝ → ℝ}
    (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s (fun _ : ι => (1:ℝ)) S (J S x) = x)
    (mw : ∀ k o, MeasurableSet {q | who k q = o}) (mp : ∀ k, Measurable (pt k)) (n : ℕ) {T : U × (ℕ → ℝ) → ℝ} (mT : Measurable T)
    {k : ℝ} (k0 : 0 < k)
    (h : ∫⁻ q : U × Space ℝ ι, ENNReal.ofReal ((T (q.1, asks who pt (grad s fun _ : ι =>
        (1:ℝ)) 0 q.1 (data lam s (fun _ => 1) q.2) n) -
      post lam s (fun _ => 1) J q.2) ^ 2) ∂μ.prod (stdGaussian _) ≤ ENNReal.ofReal ((lam + Fintype.card ι / s ^ 2)⁻¹ / k)) :
    (k * Fintype.card ι - lam * s ^ 2) / (1 + k) ≤ n := by
  have H0 : 0 < lam + Fintype.card ι / s ^ 2 := by positivity
  obtain ⟨H, hH⟩ : ∃ H, H = lam + Fintype.card ι / s ^ 2 := ⟨_, rfl⟩
  have e : J univ 1 = H⁻¹ := by
    have := hJ univ 1
    simp only [prec, sum_const, card_univ, smul_eq_mul, nsmul_eq_mul] at this
    have i1 : ⟪(1:ℝ), J univ 1⟫ = J univ 1 := by simp
    rw [i1] at this
    rw [← hH] at H0
    have : H * J univ 1 = 1 := by rw [hH]; linear_combination this
    exact eq_inv_of_mul_eq_one_right this
  rw [← hH] at H0 h
  have i1 : ∀ x : ℝ, ⟪(1:ℝ), x⟫ = x := fun x => by simp
  have g := gradient_reads (μ := μ) l0 s0 hJ mw mp n mT (1:ℝ) (r := H⁻¹ ^ 2 / s ^ 2) k0 (by positivity) (fun j => by rw [i1, e])
    (by simpa only [i1, e] using h)
  rw [i1, e, Real.norm_eq_abs, sq_abs] at g
  have k1 : 0 < 1 + k := by linarith
  rw [div_le_iff₀ k1]
  have g' : (k / (1 + k) * H⁻¹ - lam * H⁻¹ ^ 2) * (H ^ 2 * s ^ 2 * (1 + k)) ≤ n * (H⁻¹ ^ 2 / s ^ 2) *
      (H ^ 2 * s ^ 2 * (1 + k)) :=
    mul_le_mul_of_nonneg_right g (by positivity)
  have e1 : (k / (1 + k) * H⁻¹ - lam * H⁻¹ ^ 2) * (H ^ 2 * s ^ 2 * (1 + k)) = k * (H * s ^ 2) - lam * s ^ 2 * (1 + k) :=
      by field_simp
  have e2 : n * (H⁻¹ ^ 2 / s ^ 2) * (H ^ 2 * s ^ 2 * (1 + k)) = n * (1 + k) := by field_simp
  have e3 : H * s ^ 2 = lam * s ^ 2 + Fintype.card ι := by rw [hH]; field_simp
  rw [e1, e2, e3] at g'
  linarith

omit [MeasurableSpace U] in
/-- `prop:f-finite-data`(iii): the sampler that evaluates the gradient of each datum once, at the point `0`, knows the mean of the
posterior exactly, whatever the parameter and the errors are. No bound on the cost of further effective samples can hold for all
samplers of this kind. -/
theorem one_pass (hJ : ∀ S x, prec lam s a S (J S x) = x) (w : E) : ∃ who : ℕ → U × (ℕ → E) → Option ι,
    (∀ k q q', who k q = who k q') ∧ ∃ T : U × (ℕ → E) → ℝ,
      (∀ u u' x, T (u, x) = T (u', x)) ∧ (∀ u, Continuous fun x => T (u, x)) ∧
      ∀ u (x : Space E ι), T (u, asks who (fun _ _ => 0) (grad s a) 0 u (data lam s a x) (Fintype.card ι)) =
        ⟪w, post lam s a J x⟫ := by
  classical
  let e := Fintype.equivFin ι
  let who : ℕ → U × (ℕ → E) → Option ι := fun k _ => if h : k < Fintype.card ι then some (e.symm ⟨k, h⟩) else none
  refine ⟨who, fun k q q' => rfl, fun q => -∑ i, ⟪J univ w, q.2 (e i)⟫, fun _ _ _ => rfl, fun u => by fun_prop, fun u x => ?_⟩
  have key : ∀ n (y : ι → ℝ) k, k < n → ∀ h : k < Fintype.card ι,
      asks who (fun _ _ => 0) (grad s a) 0 u y n k = grad s a (e.symm ⟨k, h⟩) 0 (y (e.symm ⟨k, h⟩)) := fun n y => by
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk h
      rw [asks]
      rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl | h'
      · rw [Function.update_self]; simp only [who, dif_pos h]; rfl
      · rw [Function.update_of_ne h'.ne]; exact ih k h' h
  rw [← post_eq hJ]
  dsimp only
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [key _ _ _ (e i).2 (e i).2]
  simp only [Fin.eta, Equiv.symm_apply_apply, grad, inner_zero_right, zero_sub, coef, real_inner_smul_right]
  rw [real_inner_comm (a i) (J univ w)]
  ring

end RTS.CostGrad
