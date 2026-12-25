import RTS.Basics.MarkovChains.ReversibleChains

/-!
# Convergence of Markov chains in finite-dimensional distributions (a tool for `res:radial-chain`)

The chains `x⁽ⁿ⁾` live on spaces `X n` that change with `n`, and maps `p n` send them to one proper metric space `V`.
`StepLimit` states that one step of `x⁽ⁿ⁾`, seen through `p n`, converges to one step of a kernel `P` on `V` whenever the
starting points converge. If `P` has the Feller property, then the finite-dimensional distributions converge (`fdd`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace RTS.LargeFeller

open ReversibleChain

/-! ### Continuous convergence of functions -/

section conv

variable {V : Type*} [PseudoMetricSpace V] {X : ℕ → Type*}

/-- `G_n(x_n) → g(s)` whenever `p_n(x_n) → s`, also along subsequences. -/
def Conv (p : ∀ n, X n → V) (G : ∀ n, X n → ℂ) (g : V → ℂ) : Prop :=
  ∀ (n : ℕ → ℕ) (x : ∀ j, X (n j)) (s : V), Tendsto n atTop atTop →
    Tendsto (fun j => p (n j) (x j)) atTop (𝓝 s) → Tendsto (fun j => G (n j) (x j)) atTop (𝓝 (g s))

variable {p : ∀ n, X n → V} {G G' : ∀ n, X n → ℂ} {g g' : V → ℂ}

theorem Conv.of_cont (hg : Continuous g) : Conv p (fun n x => g (p n x)) g :=
  fun _ _ s _ h => (hg.tendsto s).comp h

theorem Conv.mul (h : Conv p G g) (h' : Conv p G' g') :
    Conv p (fun n x => G n x * G' n x) fun s => g s * g' s :=
  fun n x s hn hx => (h n x s hn hx).mul (h' n x s hn hx)

/-- Continuous convergence is uniform over a compact set. -/
theorem Conv.unif (h : Conv p G g) (hg : Continuous g) {K : Set V} (hK : IsCompact K) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ x : X n, p n x ∈ K → ‖G n x - g (p n x)‖ ≤ ε := by
  by_contra hn
  push Not at hn
  choose n hN x hx hε using hn
  obtain ⟨s, -, φ, hφ, hs⟩ := hK.tendsto_subseq hx
  have a := h (fun j => n (φ j)) (fun j => x (φ j)) s
    (tendsto_atTop_mono (fun j => (hφ.id_le j).trans (hN _)) tendsto_id) hs
  have b := (hg.tendsto s).comp hs
  have c := (a.sub b).norm
  rw [sub_self, norm_zero] at c
  obtain ⟨j, hj⟩ := (c.eventually (gt_mem_nhds ε0)).exists
  exact absurd (hε (φ j)) (not_lt.mpr hj.le)

/-- A cutoff: `1` on the ball of radius `R` and `0` outside the ball of radius `R + 1`. -/
noncomputable def cut (c : V) (R : ℝ) (s : V) : ℝ := max 0 (min 1 (R + 1 - dist s c))

theorem cut_cont (c : V) (R : ℝ) : Continuous (cut c R) := by unfold cut; fun_prop

theorem cut_mem (c : V) (R : ℝ) (s : V) : 0 ≤ cut c R s ∧ cut c R s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cut_out {c : V} {R : ℝ} {s : V} (h : s ∉ Metric.closedBall c (R + 1)) : cut c R s = 0 := by
  rw [Metric.mem_closedBall, not_le] at h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem cut_in {c : V} {R : ℝ} {s : V} (h : dist s c ≤ R) : cut c R s = 1 := by
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]

variable [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [∀ n, MeasurableSpace (X n)]

/-- If the laws `ν_j`, seen through `p`, converge weakly to `μ` and `G_n → g` continuously, then `∫ G dν_j → ∫ g dμ`. -/
theorem Conv.integral (mp : ∀ n, Measurable (p n)) (mG : ∀ n, Measurable (G n)) (h : Conv p G g) (hg : Continuous g)
    {B : ℝ} (bG : ∀ n x, ‖G n x‖ ≤ B) (bg : ∀ s, ‖g s‖ ≤ B) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ν : ∀ j, Measure (X (n j))} [∀ j, IsProbabilityMeasure (ν j)] {μ : Measure V} [IsProbabilityMeasure μ]
    (hν : ∀ f : V → ℂ, Continuous f → (∃ C, ∀ s, ‖f s‖ ≤ C) →
      Tendsto (fun j => ∫ x, f (p (n j) x) ∂ν j) atTop (𝓝 (∫ s, f s ∂μ))) :
    Tendsto (fun j => ∫ x, G (n j) x ∂ν j) atTop (𝓝 (∫ s, g s ∂μ)) := by
  obtain ⟨c⟩ : Nonempty V := nonempty_of_isProbabilityMeasure μ
  have B0 : 0 ≤ B := (norm_nonneg _).trans (bg c)
  have iG : ∀ j, Integrable (G (n j)) (ν j) := fun j =>
    .of_bound (mG _).aestronglyMeasurable B (.of_forall fun x => bG _ x)
  have ig : ∀ j, Integrable (fun x => g (p (n j) x)) (ν j) := fun j =>
    .of_bound (hg.measurable.comp (mp _)).aestronglyMeasurable B (.of_forall fun x => bg _)
  have key : Tendsto (fun j => ∫ x, (G (n j) x - g (p (n j) x)) ∂ν j) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε ε0
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (4 * (B + 1)) := ⟨_, rfl⟩
    have δ0 : 0 < δ := by rw [hδ]; positivity
    have δB : 2 * B * δ ≤ ε / 2 := by
      rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    -- a ball that carries most of the mass of the limit
    have lim : Tendsto (fun R : ℕ => ∫ s, cut c R s ∂μ) atTop (𝓝 1) := by
      have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun (R : ℕ) s => cut c R s)
        (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun R => (cut_cont c R).aestronglyMeasurable) (integrable_const _)
        (fun R => .of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (cut_mem c R s).1]; exact (cut_mem c R s).2)
        (.of_forall fun s => tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop ⌈dist s c⌉₊] with R hR
          exact (cut_in ((Nat.le_ceil _).trans (by exact_mod_cast hR))).symm))
      simpa using this
    obtain ⟨R, hR⟩ := (lim.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).exists
    have hc : Tendsto (fun j => ∫ x, cut c R (p (n j) x) ∂ν j) atTop (𝓝 (∫ s, cut c R s ∂μ)) := by
      have := hν (fun s => (cut c R s : ℂ)) (Complex.continuous_ofReal.comp (cut_cont c R)) ⟨1, fun s => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cut_mem c R s).1]; exact (cut_mem c R s).2⟩
      have r := (Complex.continuous_re.tendsto _).comp this
      have e1 : ∀ j, ∫ x, ((cut c R (p (n j) x) : ℝ) : ℂ) ∂ν j = ((∫ x, cut c R (p (n j) x) ∂ν j : ℝ) : ℂ) :=
        fun j => integral_ofReal
      have e2 : ∫ s, ((cut c R s : ℝ) : ℂ) ∂μ = ((∫ s, cut c R s ∂μ : ℝ) : ℂ) := integral_ofReal
      simp only [Function.comp_def, e1, e2, Complex.ofReal_re] at r
      exact r
    obtain ⟨N, hN⟩ := h.unif hg (isCompact_closedBall c ((R : ℝ) + 1)) (by linarith : 0 < ε / 4)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp ((hc.eventually (lt_mem_nhds hR)).and (hn.eventually_ge_atTop N))
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨h1, h2⟩ := hJ j hj
    have ic : Integrable (fun x => cut c R (p (n j) x)) (ν j) :=
      .of_bound ((cut_cont c R).measurable.comp (mp _)).aestronglyMeasurable 1 (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cut_mem c R _).1]; exact (cut_mem c R _).2)
    have pt : ∀ x, ‖G (n j) x - g (p (n j) x)‖ ≤ (ε / 4 + 2 * B) - 2 * B * cut c R (p (n j) x) := fun x => by
      obtain ⟨c0, c1⟩ := cut_mem c R (p (n j) x)
      by_cases hx : p (n j) x ∈ Metric.closedBall c ((R : ℝ) + 1)
      · have := hN _ h2 x hx
        nlinarith
      · rw [cut_out hx]
        have := norm_sub_le (G (n j) x) (g (p (n j) x))
        linarith [bG (n j) x, bg (p (n j) x)]
    have m := norm_integral_le_of_norm_le ((integrable_const (ε / 4 + 2 * B)).sub (ic.const_mul (2 * B)))
      (.of_forall pt)
    have e : ∫ x, ((ε / 4 + 2 * B) - 2 * B * cut c R (p (n j) x)) ∂ν j =
        (ε / 4 + 2 * B) - 2 * B * ∫ x, cut c R (p (n j) x) ∂ν j := by
      rw [integral_sub (integrable_const _) (ic.const_mul _), integral_const_mul]; simp
    rw [dist_zero_right]
    refine (m.trans_eq e).trans_lt ?_
    have : 2 * B * (1 - δ) ≤ 2 * B * ∫ x, cut c R (p (n j) x) ∂ν j := mul_le_mul_of_nonneg_left h1.le (by positivity)
    linarith
  have := key.add (hν g hg ⟨B, bg⟩)
  rw [zero_add] at this
  refine this.congr fun j => ?_
  have a := integral_add ((iG j).sub (ig j)) (ig j)
  simp only [Pi.sub_apply] at a
  rw [← a]
  exact integral_congr_ae (.of_forall fun x => by simp)

end conv

/-! ### Products along a chain -/

section chain

variable {Y : Type*} [MeasurableSpace Y] {T : Kernel Y Y}

/-- `bk T F m k x = E[F_{k+1}(x_{k+1}) ⋯ F_{k+m}(x_{k+m}) | x_k = x]`. -/
noncomputable def bk (T : Kernel Y Y) (F : ℕ → Y → ℂ) : ℕ → ℕ → Y → ℂ
  | 0, _ => fun _ => 1
  | m + 1, k => fun x => ∫ y, F (k + 1) y * bk T F m (k + 1) y ∂T x

theorem bk_meas {F : ℕ → Y → ℂ} (mF : ∀ k, Measurable (F k)) : ∀ m k, Measurable (bk T F m k)
  | 0, _ => measurable_const
  | m + 1, k => ((mF (k + 1)).mul (bk_meas mF m (k + 1))).stronglyMeasurable.integral_kernel.measurable

variable [IsMarkovKernel T]

theorem bk_bound {F : ℕ → Y → ℂ} (bF : ∀ k y, ‖F k y‖ ≤ 1) : ∀ m k y, ‖bk T F m k y‖ ≤ 1
  | 0, _, _ => by simp [bk]
  | m + 1, k, y => by
    rw [bk]
    refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun z => ?_)).trans (by simp)
    rw [norm_mul]; exact mul_le_one₀ (bF _ _) (norm_nonneg _) (bk_bound bF m (k + 1) z)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0}
  {π : Measure Y} [IsProbabilityMeasure π] {x : ℕ → Ω → Y}

omit [IsMarkovKernel T] [IsProbabilityMeasure Q] [IsProbabilityMeasure π] in
theorem past_meas (C : Chain Q ℱ T π x) (k : ℕ) : Measurable[ℱ k] fun ω (i : Fin (k + 1)) => x i ω :=
  (@measurable_pi_iff _ _ _ (ℱ k) _ _).mpr fun i =>
    (C.adapted i).mono (ℱ.mono (Nat.lt_succ_iff.mp i.2)) le_rfl

/-- The joint law of the past and the next state. -/
theorem past_law (C : Chain Q ℱ T π x) (k : ℕ) :
    Q.map (fun ω => ((fun i : Fin (k + 1) => x i ω), x (k + 1) ω)) =
      (Q.map fun ω (i : Fin (k + 1)) => x i ω) ⊗ₘ
        (T.comap (fun h : Fin (k + 1) → Y => h (Fin.last k)) (measurable_pi_apply _)) := by
  have mk := past_meas C k
  have mk0 : Measurable fun ω (i : Fin (k + 1)) => x i ω := mk.mono (ℱ.le k) le_rfl
  have m1 : Measurable fun ω => ((fun i : Fin (k + 1) => x i ω), x (k + 1) ω) := mk0.prodMk (C.meas _)
  have : IsProbabilityMeasure (Q.map fun ω (i : Fin (k + 1)) => x i ω) :=
    (Measure.isProbabilityMeasure_map_iff mk0.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map fun ω => ((fun i : Fin (k + 1) => x i ω), x (k + 1) ω)) :=
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).mpr inferInstance
  refine Measure.ext_prod_iff.mpr fun {B A} hB hA => ?_
  rw [Measure.map_apply m1 (hB.prod hA), Measure.compProd_apply_prod hB hA, setLIntegral_map hB
    (Kernel.measurable_coe _ hA) mk0]
  exact C.next k A hA _ (mk hB)

theorem step_int (C : Chain Q ℱ T π x) (k : ℕ) {φ : (Fin (k + 1) → Y) → ℂ} (mφ : Measurable φ) (bφ : ∀ h, ‖φ h‖ ≤ 1)
    {H : Y → ℂ} (mH : Measurable H) (bH : ∀ y, ‖H y‖ ≤ 1) :
    ∫ ω, φ (fun i => x i ω) * H (x (k + 1) ω) ∂Q = ∫ ω, φ (fun i => x i ω) * ∫ y, H y ∂T (x k ω) ∂Q := by
  have mk0 : Measurable fun ω (i : Fin (k + 1)) => x i ω := (past_meas C k).mono (ℱ.le k) le_rfl
  have m1 : Measurable fun ω => ((fun i : Fin (k + 1) => x i ω), x (k + 1) ω) := mk0.prodMk (C.meas _)
  have : IsProbabilityMeasure (Q.map fun ω (i : Fin (k + 1)) => x i ω) :=
    (Measure.isProbabilityMeasure_map_iff mk0.aemeasurable).mpr inferInstance
  have mf : Measurable fun q : (Fin (k + 1) → Y) × Y => φ q.1 * H q.2 := (mφ.comp measurable_fst).mul (mH.comp measurable_snd)
  have e1 : ∫ ω, φ (fun i => x i ω) * H (x (k + 1) ω) ∂Q =
      ∫ q, φ q.1 * H q.2 ∂Q.map (fun ω => ((fun i : Fin (k + 1) => x i ω), x (k + 1) ω)) :=
    (integral_map m1.aemeasurable mf.aestronglyMeasurable).symm
  have mT : Measurable fun h : Fin (k + 1) → Y => φ h * ∫ y, H y ∂T (h (Fin.last k)) :=
    mφ.mul (mH.stronglyMeasurable.integral_kernel.measurable.comp (measurable_pi_apply _))
  rw [e1, past_law C k, Measure.integral_compProd (.of_bound mf.aestronglyMeasurable 1 (.of_forall fun q => by
    rw [norm_mul]; exact mul_le_one₀ (bφ _) (norm_nonneg _) (bH _)))]
  simp only [Kernel.comap_apply, integral_const_mul]
  exact integral_map mk0.aemeasurable mT.aestronglyMeasurable

theorem chain_prod (C : Chain Q ℱ T π x) {F : ℕ → Y → ℂ} (mF : ∀ k, Measurable (F k)) (bF : ∀ k y, ‖F k y‖ ≤ 1)
    (m : ℕ) : ∀ (k : ℕ) (φ : (Fin (k + 1) → Y) → ℂ), Measurable φ → (∀ h, ‖φ h‖ ≤ 1) →
      ∫ ω, φ (fun i => x i ω) * ∏ i ∈ Finset.range m, F (k + 1 + i) (x (k + 1 + i) ω) ∂Q =
        ∫ ω, φ (fun i => x i ω) * bk T F m k (x k ω) ∂Q := by
  induction m with
  | zero => intro k φ _ _; simp [bk]
  | succ m ih =>
    intro k φ mφ bφ
    let φ' : (Fin (k + 1 + 1) → Y) → ℂ := fun h => φ (fun i => h i.castSucc) * F (k + 1) (h (Fin.last (k + 1)))
    have mφ' : Measurable φ' :=
      (mφ.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)).mul ((mF _).comp (measurable_pi_apply _))
    have bφ' : ∀ h, ‖φ' h‖ ≤ 1 := fun h => by
      simp only [φ', norm_mul]; exact mul_le_one₀ (bφ _) (norm_nonneg _) (bF _ _)
    have h := ih (k + 1) φ' mφ' bφ'
    have e1 : ∀ ω, φ (fun i => x i ω) * ∏ i ∈ Finset.range (m + 1), F (k + 1 + i) (x (k + 1 + i) ω) =
        φ' (fun i => x i ω) * ∏ i ∈ Finset.range m, F (k + 1 + 1 + i) (x (k + 1 + 1 + i) ω) := fun ω => by
      have a : ∏ i ∈ Finset.range m, F (k + 1 + (i + 1)) (x (k + 1 + (i + 1)) ω) =
          ∏ i ∈ Finset.range m, F (k + 1 + 1 + i) (x (k + 1 + 1 + i) ω) := Finset.prod_congr rfl fun i _ => by
        rw [show k + 1 + (i + 1) = k + 1 + 1 + i by omega]
      rw [Finset.prod_range_succ', a]
      simp only [φ', Fin.val_castSucc, Fin.val_last, Nat.add_zero]
      ring
    simp only [e1]
    rw [h]
    have s := step_int C k mφ bφ (H := fun y => F (k + 1) y * bk T F m (k + 1) y) ((mF _).mul (bk_meas mF _ _)) fun y => by
      rw [norm_mul]; exact mul_le_one₀ (bF _ _) (norm_nonneg _) (bk_bound bF _ _ _)
    refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) s
    simp only [φ', Fin.val_castSucc, Fin.val_last]; ring

/-- The mean of a product along the first `N + 1` states. -/
theorem chain_mean (C : Chain Q ℱ T π x) {F : ℕ → Y → ℂ} (mF : ∀ k, Measurable (F k)) (bF : ∀ k y, ‖F k y‖ ≤ 1)
    (N : ℕ) : ∫ ω, ∏ i ∈ Finset.range (N + 1), F i (x i ω) ∂Q = ∫ y, F 0 y * bk T F N 0 y ∂π := by
  have h := chain_prod C mF bF N 0 (fun h => F 0 (h 0)) ((mF 0).comp (measurable_pi_apply _)) fun h => bF _ _
  have e1 : ∀ ω, ∏ i ∈ Finset.range (N + 1), F i (x i ω) =
      F 0 (x 0 ω) * ∏ i ∈ Finset.range N, F (0 + 1 + i) (x (0 + 1 + i) ω) := fun ω => by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show 0 + 1 + i = i + 1 by omega]
  simp only [e1]
  refine h.trans ?_
  have m : Measurable fun y => F 0 y * bk T F N 0 y := (mF 0).mul (bk_meas mF _ _)
  rw [← C.start, integral_map (C.meas 0).aemeasurable m.aestronglyMeasurable]
  rfl

end chain

/-! ### Convergence of the finite-dimensional distributions -/

section fdd

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

/-- One step from `x_n`, seen through `p`, converges in law to one step of `P` from `s` whenever `p_n(x_n) → s`. -/
def StepLimit (p : ∀ n, X n → V) (T : ∀ n, Kernel (X n) (X n)) (P : Kernel V V) : Prop :=
  ∀ f : V → ℂ, Continuous f → (∃ C, ∀ s, ‖f s‖ ≤ C) → Conv p (fun n x => ∫ y, f (p n y) ∂T n x) fun s => ∫ y, f y ∂P s

/-- `P` maps bounded continuous functions to continuous functions. -/
def Feller (P : Kernel V V) : Prop :=
  ∀ f : V → ℂ, Continuous f → (∃ C, ∀ s, ‖f s‖ ≤ C) → Continuous fun s => ∫ y, f y ∂P s

variable {p : ∀ n, X n → V} {T : ∀ n, Kernel (X n) (X n)} [∀ n, IsMarkovKernel (T n)] {P : Kernel V V} [IsMarkovKernel P]

theorem bk_conv (mp : ∀ n, Measurable (p n)) (hT : StepLimit p T P) (hP : Feller P) {f : ℕ → V → ℂ}
    (cf : ∀ k, Continuous (f k)) (bf : ∀ k s, ‖f k s‖ ≤ 1) : ∀ m k,
      Conv p (fun n => bk (T n) (fun k x => f k (p n x)) m k) (bk P f m k) ∧ Continuous (bk P f m k)
  | 0, k => ⟨fun _ _ _ _ _ => tendsto_const_nhds, continuous_const⟩
  | m + 1, k => by
    obtain ⟨h1, h2⟩ := bk_conv mp hT hP cf bf m (k + 1)
    have mf : ∀ n k, Measurable fun x => f k (p n x) := fun n k => (cf k).measurable.comp (mp n)
    have cg : Continuous fun s => f (k + 1) s * bk P f m (k + 1) s := (cf _).mul h2
    have bg : ∀ s, ‖f (k + 1) s * bk P f m (k + 1) s‖ ≤ 1 := fun s => by
      rw [norm_mul]; exact mul_le_one₀ (bf _ _) (norm_nonneg _) (bk_bound bf _ _ _)
    refine ⟨fun n x s hn hx => ?_, hP _ cg ⟨1, bg⟩⟩
    have H := (Conv.of_cont (p := p) (cf (k + 1))).mul h1
    have mG : ∀ n, Measurable fun x => f (k + 1) (p n x) * bk (T n) (fun k x => f k (p n x)) m (k + 1) x :=
      fun n => (mf n _).mul (bk_meas (mf n) _ _)
    exact H.integral mp mG cg (B := 1) (fun n x => by
      rw [norm_mul]; exact mul_le_one₀ (bf _ _) (norm_nonneg _) (bk_bound (fun k y => bf k _) _ _ _)) bg hn
        (ν := fun j => T (n j) (x j)) (μ := P s) fun f cf bf => hT f cf bf n x s hn hx

variable {Ω : ℕ → Type*} {m0 : ∀ n, MeasurableSpace (Ω n)} {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
  {ℱ : ∀ n, Filtration ℕ (m0 n)} {ν : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (ν n)] {x : ∀ n, ℕ → Ω n → X n}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {ℱ' : Filtration ℕ m'}
  {μ : Measure V} [IsProbabilityMeasure μ] {ζ : ℕ → Ω' → V}

/-- **Convergence of the finite-dimensional distributions.** The chains `x⁽ⁿ⁾` with kernels `T n` start from laws `ν n` that
converge, seen through `p`, to `μ`. If one step converges and `P` has the Feller property, then `(p x_0, …, p x_N)` converges
in law to the first `N + 1` states of the chain with kernel `P` and start `μ`. -/
theorem fdd (C : ∀ n, Chain (Q n) (ℱ n) (T n) (ν n) (x n)) (C' : Chain Q' ℱ' P μ ζ) (mp : ∀ n, Measurable (p n))
    (hT : StepLimit p T P) (hP : Feller P) (h0 : TendstoInDistribution p atTop (id : V → V) ν μ) (N : ℕ) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 fun k : Fin (N + 1) => p n (x n k ω)) atTop
      (fun ω => WithLp.toLp 2 fun k : Fin (N + 1) => ζ k ω) Q Q' := by
  have m1 : ∀ n, Measurable fun ω => (WithLp.toLp 2 fun k : Fin (N + 1) => p n (x n k ω) : PiLp 2 fun _ : Fin (N + 1) => V) :=
    fun n => (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k => (mp n).comp ((C n).meas k))
  have m2 : Measurable fun ω => (WithLp.toLp 2 fun k : Fin (N + 1) => ζ k ω : PiLp 2 fun _ : Fin (N + 1) => V) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k => C'.meas k)
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (m1 n).aemeasurable) m2.aemeasurable fun t => ?_
  let f : ℕ → V → ℂ := fun k s => if h : k < N + 1 then Complex.exp ((⟪s, t ⟨k, h⟩⟫ : ℝ) * Complex.I) else 1
  have cf : ∀ k, Continuous (f k) := fun k => by
    by_cases h : k < N + 1
    · simp only [f, h, dite_true]; fun_prop
    · simp only [f, h, dite_false]; fun_prop
  have bf : ∀ k s, ‖f k s‖ ≤ 1 := fun k s => by
    by_cases h : k < N + 1
    · simp only [f, h, dite_true]; rw [Complex.norm_exp_ofReal_mul_I]
    · rw [show f k s = 1 from dif_neg h, norm_one]
  have ex : ∀ y : Fin (N + 1) → V, Complex.exp ((⟪(WithLp.toLp 2 y : PiLp 2 fun _ : Fin (N + 1) => V), t⟫ : ℝ) * Complex.I) =
      ∏ k : Fin (N + 1), f k (y k) := fun y => by
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [f, k.2, dite_true]
  have L : ∀ n, charFun ((Q n).map fun ω => (WithLp.toLp 2 fun k : Fin (N + 1) => p n (x n k ω) :
      PiLp 2 fun _ : Fin (N + 1) => V)) t =
        ∫ y, f 0 (p n y) * bk (T n) (fun k x => f k (p n x)) N 0 y ∂ν n := fun n => by
    rw [charFun_apply, integral_map (m1 n).aemeasurable (by fun_prop)]
    simp only [ex]
    rw [← chain_mean (C n) (F := fun k x => f k (p n x)) (fun k => (cf k).measurable.comp (mp n)) (fun k y => bf k _) N]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    exact (Finset.prod_range fun k => f k (p n (x n k ω))).symm
  have L' : charFun (Q'.map fun ω => (WithLp.toLp 2 fun k : Fin (N + 1) => ζ k ω : PiLp 2 fun _ : Fin (N + 1) => V)) t =
      ∫ y, f 0 y * bk P f N 0 y ∂μ := by
    rw [charFun_apply, integral_map m2.aemeasurable (by fun_prop)]
    simp only [ex]
    rw [← chain_mean C' (fun k => (cf k).measurable) bf N]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    exact (Finset.prod_range fun k => f k (ζ k ω)).symm
  simp only [L, L']
  obtain ⟨h1, h2⟩ := bk_conv mp hT hP cf bf N 0
  have mf : ∀ n k, Measurable fun x => f k (p n x) := fun n k => (cf k).measurable.comp (mp n)
  have mG : ∀ n, Measurable fun x => f 0 (p n x) * bk (T n) (fun k x => f k (p n x)) N 0 x :=
    fun n => (mf n _).mul (bk_meas (mf n) _ _)
  exact ((Conv.of_cont (p := p) (cf 0)).mul h1).integral mp mG ((cf 0).mul h2)
    (B := 1) (fun n x => by
      rw [norm_mul]; exact mul_le_one₀ (bf _ _) (norm_nonneg _) (bk_bound (fun k y => bf k _) _ _ _)) (fun s => by
      rw [norm_mul]; exact mul_le_one₀ (bf _ _) (norm_nonneg _) (bk_bound bf _ _ _)) (n := id) tendsto_id
    (ν := ν) (μ := μ) fun g cg bg => by
      obtain ⟨B, hB⟩ := bg
      have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ (fun n => (mp n).aemeasurable)
        aemeasurable_id).mp h0 (BoundedContinuousFunction.ofNormedAddCommGroup g cg B hB)
      exact this

end fdd

end RTS.LargeFeller
