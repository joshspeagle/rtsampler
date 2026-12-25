import RTS.Bias.NoisySchemes.NoiseShiftKdkRdkd

/-!
# The mean over all score evaluations of RDKD (paper: `prop:noisy-scheme`(iv))

`evs` adds a function over the positions of all score evaluations of a word, which are the positions before its kicks with a
nonzero arc. For RDKD the mean of this sum over a trajectory is a combination of means of records after `n` steps with a given
scheme of the last step (`mean_first`, `mean_next`, `mean_last`), because the scheme of a step is independent of the steps
before it. The weights do not depend on the noise and add up to `(5K + 1)/4`, the mean number of evaluations (`rd_one`).
`rdkd_reads`: the noise shifts the mean over all score evaluations by `(13/16) η Cov(f, L)` up to `o(h²)`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixReads

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord BiasKernel BiasMain BiasTame BiasSource BiasRun
open BiasDrift MixtWord BiasPot BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixRecord NmixScheme NmixConst NmixCases
open CoordPath (seqL cons cons_law measurable_cons)
open BiasNoise (Pot covL)

universe u

/-! ### The next choice -/

section choices

variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

/-- Functions of the first choices and of the next one are integrable. -/
theorem int_ch (g : List J → J → ℝ) (n : ℕ) : Integrable (fun c : ℕ → J => g (ch n c) (c n)) (seqL P) := by
  have e : ∀ c : ℕ → J, ch n c = List.ofFn fun i : Fin n => c i := fun c =>
    List.ext_getElem (by simp [ch]) fun i h1 h2 => by simp [ch]
  have m0 : Measurable fun (c : ℕ → J) (i : Fin n) => c i := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
  have m : Measurable fun c : ℕ → J => ((fun i : Fin n => c i, c n) : (Fin n → J) × J) := m0.prodMk (measurable_pi_apply n)
  have i : Integrable (fun q : (Fin n → J) × J => g (List.ofFn q.1) q.2)
      ((seqL P).map fun c : ℕ → J => ((fun i : Fin n => c i, c n) : (Fin n → J) × J)) := Integrable.of_finite
  have := i.comp_measurable m
  simp only [e]
  exact this

/-- The next choice is independent of the first ones. -/
theorem last_one (n : ℕ) : ∀ g : List J → J → ℝ,
    ∫ c, g (ch n c) (c n) ∂seqL P = ∑ j, P.real {j} * ∫ c, g (ch n c) j ∂seqL P := by
  induction n with
  | zero =>
    intro g
    have a := mean_one P (g []) 0
    have b : ∀ j, ∫ c : ℕ → J, g (ch 0 c) j ∂seqL P = g [] j := fun j => by
      change ∫ _ : ℕ → J, g [] j ∂seqL P = _
      rw [integral_const, probReal_univ, one_smul]
    simp only [b]
    exact a
  | succ n ih =>
    intro g
    have s : ∀ (i : J) (c : ℕ → J), ch (n + 1) (cons (i, c)) = i :: ch n c := fun i c => ch_ex (some i) n c
    have l : ∀ i, ∫ c, g (ch (n + 1) (cons (i, c))) (cons (i, c) (n + 1)) ∂seqL P =
        ∑ j, P.real {j} * ∫ c, g (ch (n + 1) (cons (i, c))) j ∂seqL P := fun i => by
      simp only [s]
      exact ih fun l j => g (i :: l) j
    rw [int_cons (int_ch P g (n + 1))]
    simp only [l]
    rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, int_cons (F := fun c => g (ch (n + 1) c) j) (int_ch P (fun l _ => g l j) (n + 1))]

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

/-- The next choice is independent of the first ones, of the velocity and of the noises. -/
theorem last_nu (n : ℕ) {g : List J → J → Dir E × (ℕ → E) → ℝ} (mg : ∀ l j, Measurable (g l j)) {C : ℝ}
    (hg : ∀ (c : ℕ → J) j q, |g (ch n c) j q| ≤ C) :
    Integrable (fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => g (ch n θ.2.1) (θ.2.1 n) (θ.1, θ.2.2)) (nu E P) ∧
      (∀ j, Integrable (fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => g (ch n θ.2.1) j (θ.1, θ.2.2)) (nu E P)) ∧
      ∫ θ, g (ch n θ.2.1) (θ.2.1 n) (θ.1, θ.2.2) ∂nu E P =
        ∑ j, P.real {j} * ∫ θ, g (ch n θ.2.1) j (θ.1, θ.2.2) ∂nu E P := by
  have c1 : Measurable fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => (θ.2.1, ((θ.1, θ.2.2) : Dir E × (ℕ → E))) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have m2 : ∀ j, Measurable fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => g (ch n θ.2.1) j (θ.1, θ.2.2) := fun j => by
    have e := (meas_ch (J := J) n (g := fun l q => g l j q) fun l => mg l j).comp c1
    exact e
  have m1 : Measurable fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => g (ch n θ.2.1) (θ.2.1 n) (θ.1, θ.2.2) := by
    classical
    have e : (fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => g (ch n θ.2.1) (θ.2.1 n) (θ.1, θ.2.2)) =
        fun θ => ∑ j, if θ.2.1 n = j then g (ch n θ.2.1) j (θ.1, θ.2.2) else 0 := by
      funext θ; simp
    rw [e]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ (m2 j) measurable_const
    have mm : Measurable fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => θ.2.1 n :=
      (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
    exact mm (measurableSet_singleton j)
  have i1 : Integrable (fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => g (ch n θ.2.1) (θ.2.1 n) (θ.1, θ.2.2)) (nu E P) :=
    Integrable.of_bound m1.aestronglyMeasurable C (.of_forall fun θ => hg θ.2.1 _ _)
  have i2 : ∀ j, Integrable (fun θ : Dir E × ((ℕ → J) × (ℕ → E)) => g (ch n θ.2.1) j (θ.1, θ.2.2)) (nu E P) := fun j =>
    Integrable.of_bound (m2 j).aestronglyMeasurable C (.of_forall fun θ => hg θ.2.1 _ _)
  refine ⟨i1, i2, ?_⟩
  have s1 : ∀ u, Integrable (fun y : (ℕ → J) × (ℕ → E) => g (ch n y.1) (y.1 n) (u, y.2))
      ((seqL P).prod (seqL (stdGaussian E))) := fun u =>
    Integrable.of_bound (m1.comp (measurable_prodMk_left (x := u))).aestronglyMeasurable C (.of_forall fun y => hg y.1 _ _)
  have s2 : ∀ u j, Integrable (fun y : (ℕ → J) × (ℕ → E) => g (ch n y.1) j (u, y.2))
      ((seqL P).prod (seqL (stdGaussian E))) := fun u j =>
    Integrable.of_bound ((m2 j).comp (measurable_prodMk_left (x := u))).aestronglyMeasurable C (.of_forall fun y => hg y.1 _ _)
  have k : ∀ u, ∫ y, g (ch n y.1) (y.1 n) (u, y.2) ∂((seqL P).prod (seqL (stdGaussian E))) =
      ∑ j, P.real {j} * ∫ y, g (ch n y.1) j (u, y.2) ∂((seqL P).prod (seqL (stdGaussian E))) := fun u => by
    rw [integral_prod _ (s1 u)]
    refine (last_one P n fun l j => ∫ ω, g l j (u, ω) ∂seqL (stdGaussian E)).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [integral_prod _ (s2 u j)]
  have i3 : ∀ j, Integrable (fun u => P.real {j} * ∫ y, g (ch n y.1) j (u, y.2) ∂((seqL P).prod (seqL (stdGaussian E))))
      (unif E) := fun j => Integrable.const_mul (i2 j).integral_prod_left _
  rw [nu, integral_prod _ i1]
  refine (integral_congr_ae (.of_forall fun u => k u)).trans ?_
  rw [integral_finsetSum _ fun j _ => i3 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_prod _ (i2 j)]

end choices

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The evaluations of a word -/

/-- The sum of `f` over the positions of all score evaluations of a word: the positions before the kicks with a nonzero arc. -/
noncomputable def evs (L : E → ℝ) (σ : ℝ) (f : E → ℝ) : List Sub → (ℕ → E) → Phase E → ℝ
  | [], _, _ => 0
  | .drift a :: l, ω, z => evs L σ f l (sh ω) (am L σ (.drift a) (ω 0) z)
  | .kick a :: l, ω, z => (if a = 0 then 0 else f z.1) + evs L σ f l (sh ω) (am L σ (.kick a) (ω 0) z)

variable {L : E → ℝ} {m b M Γ γ σ : ℝ} {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem evs_app (l l' : List Sub) : ∀ (ω : ℕ → E) (z : Phase E),
    evs L σ f (l ++ l') ω z = evs L σ f l ω z + evs L σ f l' (fun i => ω (l.length + i)) (rn L σ l ω z) ∧
      rn L σ (l ++ l') ω z = rn L σ l' (fun i => ω (l.length + i)) (rn L σ l ω z) := by
  induction l with
  | nil => intro ω z; simp [evs, rn_nil]
  | cons s l ih =>
    intro ω z
    have e : (fun i => ω ((s :: l).length + i)) = fun i => sh ω (l.length + i) := by
      funext i; rw [sh, List.length_cons]; congr 1; omega
    obtain ⟨h1, h2⟩ := ih (sh ω) (am L σ s (ω 0) z)
    rw [e]
    refine ⟨?_, h2⟩
    cases s with
    | drift a => exact h1
    | kick a => exact (congrArg (fun q => (if a = 0 then 0 else f z.1) + q) h1).trans (add_assoc _ _ _).symm

section rdkd

variable {t : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem wf_none (s : ℝ) (l : List Bool) : wf ra rT t s none l =
    (bw ra rT none l).map (scale t) ++ [.kick (t * av ra (pe none l)), .drift s] := by
  rw [wf, Option.toList_none, List.append_nil, wx_none, List.map_append]; simp [scale]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The evaluations of one more step: at the junction unless both steps are DKD, and inside a DKD step. -/
theorem evs_step (t0 : 0 < t) (l : List Bool) (j : Bool) (ω : ℕ → E) (z : Phase E) :
    evs L σ f ((bw ra rT none (l ++ [j])).map (scale t)) ω z = evs L σ f ((bw ra rT none l).map (scale t)) ω z +
      ((if av ra (pe none l) + ra j = 0 then 0 else f (rn L σ (wf ra rT t 0 none l) ω z).1) +
        if j = true then f (rn L σ (wf ra rT t (t / 2) none l) ω z).1 else 0) := by
  rw [bw_snoc, List.map_append, (evs_app _ _ ω z).1, wf_none, wf_none, (evs_app (f := f) _ [_, _] ω z).2,
    (evs_app (f := f) _ [_, _] ω z).2]
  generalize rn L σ ((bw ra rT none l).map (scale t)) ω z = y
  generalize (fun i => ω (((bw ra rT none l).map (scale t)).length + i)) = ω'
  generalize av ra (pe none l) = a
  have p0 : (rn L σ [.kick (t * a), .drift 0] ω' y).1 = y.1 := by simp [rn_cons, rn_nil, am, act]
  rw [p0]
  congr 1
  cases j with
  | true =>
    have e : (Sub.kick (a + ra true) :: rT true).map (scale t) = [.kick (t * a), .drift (t / 2), .kick t, .drift (t / 2)] := by
      simp [ra, rT, DKD, scale, div_eq_mul_inv]
    have r : ra true = 0 := by simp [ra]
    have q : (t * a = 0) ↔ (a = 0) := by simp [t0.ne']
    rw [e, r, add_zero, if_pos rfl]
    simp only [evs, q, if_neg t0.ne', add_zero]
    rfl
  | false =>
    have e : (Sub.kick (a + ra false) :: rT false).map (scale t) = [.kick (t * (a + ra false)), .drift t] := by
      simp [rT, scale]
    have q : (t * (a + ra false) = 0) ↔ (a + ra false = 0) := by simp [t0.ne']
    rw [e, if_neg (by simp : ¬ (false = true)), add_zero]
    simp only [evs, q, add_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The evaluation at the end of the trajectory. -/
theorem evs_end (t0 : 0 < t) (l : List Bool) (ω : ℕ → E) (z : Phase E) :
    evs L σ f ((wx ra rT none l none).map (scale t)) ω z = evs L σ f ((bw ra rT none l).map (scale t)) ω z +
      if av ra (pe none l) = 0 then 0 else f (rn L σ (wf ra rT t 0 none l) ω z).1 := by
  rw [wx_none, List.map_append, (evs_app _ _ ω z).1, wf_none, (evs_app (f := f) _ [_, _] ω z).2]
  generalize rn L σ ((bw ra rT none l).map (scale t)) ω z = y
  generalize (fun i => ω (((bw ra rT none l).map (scale t)).length + i)) = ω'
  generalize av ra (pe none l) = a
  have p0 : (rn L σ [.kick (t * a), .drift 0] ω' y).1 = y.1 := by simp [rn_cons, rn_nil, am, act]
  have q : (t * a = 0) ↔ (a = 0) := by simp [t0.ne']
  rw [p0]
  simp only [List.map_cons, List.map_nil, scale, evs, q, add_zero]

end rdkd

/-! ### The means -/

section means

variable [Nontrivial E] (P : Measure Bool) [IsProbabilityMeasure P] {S lam : ℝ} {K : ℕ}

/-- An integral with two constant conditions. -/
theorem int_ite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ} (iA : Integrable A μ) (iB : Integrable B μ)
    (p q : Prop) [Decidable p] [Decidable q] : ∫ x, ((if p then 0 else A x) + if q then B x else 0) ∂μ =
      (if p then 0 else ∫ x, A x ∂μ) + if q then ∫ x, B x ∂μ else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, integral_add iA iB]

/-- The value of `f` at a record, for a given list of choices. -/
noncomputable def Fr (L : E → ℝ) (σ t : ℝ) (f : E → ℝ) (x : E) (s : ℝ) (l : List Bool) (q : Dir E × (ℕ → E)) : ℝ :=
  f (rn L σ (wf ra rT t s none l) q.2 (x, q.1)).1

/-- The evaluations of the step `j` after the steps `l`. -/
noncomputable def ev (L : E → ℝ) (σ t : ℝ) (f : E → ℝ) (x : E) (l : List Bool) (j : Bool) (q : Dir E × (ℕ → E)) : ℝ :=
  (if av ra (pe none l) + ra j = 0 then 0 else Fr L σ t f x 0 l q) + if j = true then Fr L σ t f x (t / 2) l q else 0

/-- The sum over the evaluations in the first `k` steps without the last kick. -/
noncomputable def Xs (L : E → ℝ) (σ t : ℝ) (f : E → ℝ) (x : E) (k : ℕ) (θ : Dir E × ((ℕ → Bool) × (ℕ → E))) : ℝ :=
  evs L σ f ((bw ra rT none (ch k θ.2.1)).map (scale t)) θ.2.2 (x, θ.1)

theorem mFr (h : Tame L m b M Γ γ) (σ t : ℝ) (mf : Measurable f) (x : E) (s : ℝ) (l : List Bool) :
    Measurable (Fr L σ t f x s l) := by
  have c : Measurable fun q : Dir E × (ℕ → E) => (((x, q.1), q.2) : Phase E × (ℕ → E)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have e := (meas_rn h σ (wf ra rT t s none l)).1.comp c
  exact mf.comp (measurable_fst.comp e)

theorem bFr {t s : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) (l0 : 0 ≤ lam) (hf : ∀ x, |f x| ≤ wt lam x)
    {l : List Bool} (hl : (l.length : ℝ) * t ≤ S) (x : E) (q : Dir E × (ℕ → E)) :
    |Fr L σ t f x s l q| ≤ exp (lam * (S + 2)) * wt lam x := by
  have ad := (wb_ad (α := ra) (T := rT) stp_rdkd t0 t1 s0 s1 none (l := l) (S := S) (by simpa using hl)).2
  have b : ‖(rn L σ (wf ra rT t s none l) q.2 (x, q.1)).1‖ ≤ ‖x‖ + (S + 2) := rn_norm ad.d q.2 (x, q.1)
  refine (hf _).trans ?_
  rw [wt, wt, ← exp_add]
  exact exp_le_exp.mpr (by nlinarith)

theorem mev (h : Tame L m b M Γ γ) (σ t : ℝ) (mf : Measurable f) (x : E) (l : List Bool) (j : Bool) :
    Measurable (ev L σ t f x l j) := by
  have a := mFr h σ t mf x 0 l
  have b := mFr h σ t mf x (t / 2) l
  have c1 : Measurable fun q => if av ra (pe none l) + ra j = 0 then (0 : ℝ) else Fr L σ t f x 0 l q := by
    by_cases hp : av ra (pe none l) + ra j = 0
    · simp only [if_pos hp]; exact measurable_const
    · simp only [if_neg hp]; exact a
  have c2 : Measurable fun q => if j = true then Fr L σ t f x (t / 2) l q else 0 := by
    by_cases hp : j = true
    · simp only [if_pos hp]; exact b
    · simp only [if_neg hp]; exact measurable_const
  exact c1.add c2

theorem bev {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (l0 : 0 ≤ lam) (hf : ∀ x, |f x| ≤ wt lam x)
    {l : List Bool} (hl : (l.length : ℝ) * t ≤ S) (x : E) (j : Bool) (q : Dir E × (ℕ → E)) :
    |ev L σ t f x l j q| ≤ 2 * (exp (lam * (S + 2)) * wt lam x) := by
  have a := bFr (L := L) (σ := σ) t0 t1 le_rfl zero_le_one l0 hf hl x q
  have b := bFr (L := L) (σ := σ) t0 t1 (by linarith : 0 ≤ t / 2) (by linarith) l0 hf hl x q
  have c : 0 ≤ exp (lam * (S + 2)) * wt lam x := by have := wt_pos lam x; positivity
  unfold ev
  refine (abs_add_le _ _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ?_ <;> split_ifs <;> first | assumption | (rw [abs_zero]; exact c)

/-- One more step adds its evaluations. -/
theorem Xs_succ {t : ℝ} (t0 : 0 < t) (x : E) (k : ℕ) (θ : Dir E × ((ℕ → Bool) × (ℕ → E))) :
    Xs L σ t f x (k + 1) θ = Xs L σ t f x k θ + ev L σ t f x (ch k θ.2.1) (θ.2.1 k) (θ.1, θ.2.2) := by
  rw [Xs, ch_succ, evs_step t0]; rfl

/-- A record with a given last step. -/
theorem rec_some (h : Tame L m b M Γ γ) (t0 : 0 ≤ S / K) (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ wt lam x) {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S) (x : E) (i : Bool) {r : ℝ} (r0 : 0 ≤ r)
    (r1 : r ≤ 1) :
    Integrable (fun θ : Dir E × ((ℕ → Bool) × (ℕ → E)) => Fr L σ (S / K) f x (S / K * r) (ch n θ.2.1 ++ [i]) (θ.1, θ.2.2))
        (nu E P) ∧
      ∫ θ, Fr L σ (S / K) f x (S / K * r) (ch n θ.2.1 ++ [i]) (θ.1, θ.2.2) ∂nu E P = rc L ra rT P S K σ n (some i) r f x := by
  constructor
  · refine ((last_nu P n (g := fun l i q => Fr L σ (S / K) f x (S / K * r) (l ++ [i]) q) (fun l i => mFr h σ _ mf x _ _)
      (C := exp (lam * (S + 2)) * wt lam x) fun c j q => ?_).2.1 i)
    exact bFr t0 t1 (by positivity) (mul_le_one₀ t1 r0 r1) l0 hf (by rw [List.length_append, ch_len]; exact hn) x q
  · rw [rc]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [Fr, wP, wE, wf, Option.toList_none, Option.toList_some, List.append_nil]

/-- The evaluations of a step after `n + 1` steps in the mean. -/
theorem mean_ev (h : Tame L m b M Γ γ) (p1 : P.real {true} = 1 / 2) (p2 : P.real {false} = 1 / 2) (t0 : 0 ≤ S / K)
    (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S) (x : E) (j : Bool) :
    ∫ θ, ev L σ (S / K) f x (ch (n + 1) θ.2.1) j (θ.1, θ.2.2) ∂nu E P =
      1 / 2 * ((if ra true + ra j = 0 then 0 else rc L ra rT P S K σ n (some true) 0 f x) +
        if j = true then rc L ra rT P S K σ n (some true) (1 / 2) f x else 0) +
      1 / 2 * ((if ra false + ra j = 0 then 0 else rc L ra rT P S K σ n (some false) 0 f x) +
        if j = true then rc L ra rT P S K σ n (some false) (1 / 2) f x else 0) := by
  have a := (last_nu P n (g := fun l i q => ev L σ (S / K) f x (l ++ [i]) j q) (fun l i => mev h σ _ mf x _ _)
    (C := 2 * (exp (lam * (S + 2)) * wt lam x)) fun c i q =>
      bev t0 t1 l0 hf (by rw [List.length_append, ch_len]; exact hn) x j q).2.2
  have b : ∀ i, ∫ θ, ev L σ (S / K) f x (ch n θ.2.1 ++ [i]) j (θ.1, θ.2.2) ∂nu E P =
      (if ra i + ra j = 0 then 0 else rc L ra rT P S K σ n (some i) 0 f x) +
        if j = true then rc L ra rT P S K σ n (some i) (1 / 2) f x else 0 := fun i => by
    obtain ⟨i1, e1⟩ := rec_some (σ := σ) P h t0 t1 l0 mf hf hn x i le_rfl zero_le_one
    obtain ⟨i2, e2⟩ := rec_some (σ := σ) P h t0 t1 l0 mf hf hn x i (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← e1, ← e2, ← int_ite i1 i2]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [ev, pe_snoc, av, mul_zero, mul_one_div]
  simp only [ch_succ]
  rw [a, Fintype.sum_bool, p1, p2, b, b]

/-- **The first step.** -/
theorem mean_first (h : Tame L m b M Γ γ) (p1 : P.real {true} = 1 / 2) (p2 : P.real {false} = 1 / 2) (t0 : 0 < S / K)
    (t1 : S / K ≤ 1) (S0 : 0 ≤ S) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) (x : E) :
    Integrable (Xs L σ (S / K) f x 1) (nu E P) ∧ ∫ θ, Xs L σ (S / K) f x 1 θ ∂nu E P =
      1 / 2 * rc L ra rT P S K σ 0 none (1 / 2) f x + 1 / 2 * rc L ra rT P S K σ 0 none 0 f x := by
  have z : ∀ θ, Xs L σ (S / K) f x 0 θ = 0 := fun θ => rfl
  have hl : ∀ c : ℕ → Bool, ((ch 0 c).length : ℝ) * (S / K) ≤ S := fun c => by rw [ch_len]; simpa using S0
  obtain ⟨i1, i2, e⟩ := last_nu (E := E) P 0 (g := fun l j q => ev L σ (S / K) f x l j q) (fun l i => mev h σ _ mf x _ _)
    (C := 2 * (exp (lam * (S + 2)) * wt lam x)) fun c i q => bev t0.le t1 l0 hf (hl c) x i q
  have s : ∀ θ, Xs L σ (S / K) f x 1 θ = ev L σ (S / K) f x (ch 0 θ.2.1) (θ.2.1 0) (θ.1, θ.2.2) := fun θ => by
    rw [Xs_succ t0, z, zero_add]
  have F0 : ∀ r, ∫ θ, Fr L σ (S / K) f x (S / K * r) (ch 0 θ.2.1) (θ.1, θ.2.2) ∂nu E P = rc L ra rT P S K σ 0 none r f x :=
    fun r => rfl
  refine ⟨i1.congr (.of_forall fun θ => (s θ).symm), ?_⟩
  simp only [s]
  rw [e, Fintype.sum_bool, p1, p2, ← F0, ← F0]
  congr 2 <;> refine integral_congr_ae (.of_forall fun θ => ?_)
  · simp [ev, ch_zero, pe, av, ra, div_eq_mul_inv]
  · simp [ev, ch_zero, pe, av, ra]

/-- **The next steps.** -/
theorem mean_next (h : Tame L m b M Γ γ) (p1 : P.real {true} = 1 / 2) (p2 : P.real {false} = 1 / 2) (t0 : 0 < S / K)
    (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S) (x : E) (iX : Integrable (Xs L σ (S / K) f x (n + 1)) (nu E P)) :
    Integrable (Xs L σ (S / K) f x (n + 2)) (nu E P) ∧ ∫ θ, Xs L σ (S / K) f x (n + 2) θ ∂nu E P =
      ∫ θ, Xs L σ (S / K) f x (n + 1) θ ∂nu E P + (1 / 4 * rc L ra rT P S K σ n (some true) 0 f x +
        1 / 2 * rc L ra rT P S K σ n (some false) 0 f x + 1 / 4 * rc L ra rT P S K σ n (some true) (1 / 2) f x +
          1 / 4 * rc L ra rT P S K σ n (some false) (1 / 2) f x) := by
  obtain ⟨i1, i2, e⟩ := last_nu (E := E) P (n + 1) (g := fun l j q => ev L σ (S / K) f x l j q) (fun l i => mev h σ _ mf x _ _)
    (C := 2 * (exp (lam * (S + 2)) * wt lam x)) fun c i q => bev t0.le t1 l0 hf (by rw [ch_len]; exact hn) x i q
  have s : ∀ θ, Xs L σ (S / K) f x (n + 2) θ = Xs L σ (S / K) f x (n + 1) θ +
      ev L σ (S / K) f x (ch (n + 1) θ.2.1) (θ.2.1 (n + 1)) (θ.1, θ.2.2) := fun θ => Xs_succ t0 x (n + 1) θ
  refine ⟨(iX.add i1).congr (.of_forall fun θ => (s θ).symm), ?_⟩
  simp only [s]
  rw [integral_add iX i1, e, Fintype.sum_bool, p1, p2, mean_ev P h p1 p2 t0.le t1 l0 mf hf hn,
    mean_ev P h p1 p2 t0.le t1 l0 mf hf hn]
  norm_num [ra]
  ring

/-- **The end of the trajectory.** -/
theorem mean_last (h : Tame L m b M Γ γ) (p1 : P.real {true} = 1 / 2) (p2 : P.real {false} = 1 / 2) (t0 : 0 < S / K)
    (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S) (x : E) (iX : Integrable (Xs L σ (S / K) f x (n + 1)) (nu E P)) :
    ∫ θ, evs L σ f ((wx ra rT none (ch (n + 1) θ.2.1) none).map (scale (S / K))) θ.2.2 (x, θ.1) ∂nu E P =
      ∫ θ, Xs L σ (S / K) f x (n + 1) θ ∂nu E P + 1 / 2 * rc L ra rT P S K σ n (some false) 0 f x := by
  obtain ⟨i1, i2, e⟩ := last_nu (E := E) P n
    (g := fun l i q => (if ra i = 0 then 0 else Fr L σ (S / K) f x (S / K * 0) (l ++ [i]) q))
    (fun l i => by
      by_cases hi : ra i = 0
      · simp only [if_pos hi]; exact measurable_const
      · simp only [if_neg hi]; exact mFr h σ _ mf x _ _)
    (C := exp (lam * (S + 2)) * wt lam x) fun c i q => by
      have a := bFr (L := L) (σ := σ) t0.le t1 (le_of_eq (mul_zero (S / K)).symm) (by rw [mul_zero]; exact zero_le_one) l0 hf
        (l := ch n c ++ [i]) (S := S) (by rw [List.length_append, ch_len]; exact hn) x q
      split_ifs
      · rw [abs_zero]; exact (abs_nonneg _).trans a
      · exact a
  have s : ∀ θ : Dir E × ((ℕ → Bool) × (ℕ → E)),
      evs L σ f ((wx ra rT none (ch (n + 1) θ.2.1) none).map (scale (S / K))) θ.2.2 (x, θ.1) = Xs L σ (S / K) f x (n + 1) θ +
        if ra (θ.2.1 n) = 0 then 0 else Fr L σ (S / K) f x (S / K * 0) (ch n θ.2.1 ++ [θ.2.1 n]) (θ.1, θ.2.2) := fun θ => by
    rw [evs_end t0, mul_zero, Xs, ch_succ, pe_snoc]; rfl
  simp only [s]
  rw [integral_add iX i1, e, Fintype.sum_bool, p1, p2,
    ← (rec_some (σ := σ) P h t0.le t1 l0 mf hf hn x false le_rfl zero_le_one).2]
  simp [ra]

end means

/-! ### The noise shift -/

section shift

/-- The means of `F` under `μ₁` and of `G` under `μ₀` differ by `N D` up to `N δ`. -/
def Nr (μ₁ μ₀ : Measure E) (D δ : ℝ) (F G : E → ℝ) (N : ℝ) : Prop :=
  Integrable F μ₁ ∧ Integrable G μ₀ ∧ |∫ x, F x ∂μ₁ - ∫ x, G x ∂μ₀ - N * D| ≤ N * δ

variable {μ₁ μ₀ : Measure E} {D δ : ℝ} {F G F' G' : E → ℝ} {N N' : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Nr.add [NormedSpace ℝ E] (a : Nr μ₁ μ₀ D δ F G N) (b : Nr μ₁ μ₀ D δ F' G' N') :
    Nr μ₁ μ₀ D δ (fun x => F x + F' x) (fun x => G x + G' x) (N + N') := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  refine ⟨a1.add b1, a2.add b2, ?_⟩
  rw [integral_add a1 b1, integral_add a2 b2]
  have e : ∫ x, F x ∂μ₁ + ∫ x, F' x ∂μ₁ - (∫ x, G x ∂μ₀ + ∫ x, G' x ∂μ₀) - (N + N') * D =
      (∫ x, F x ∂μ₁ - ∫ x, G x ∂μ₀ - N * D) + (∫ x, F' x ∂μ₁ - ∫ x, G' x ∂μ₀ - N' * D) := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add a3 b3)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Nr.smul [NormedSpace ℝ E] (a : Nr μ₁ μ₀ D δ F G N) {c : ℝ} (c0 : 0 ≤ c) :
    Nr μ₁ μ₀ D δ (fun x => c * F x) (fun x => c * G x) (c * N) := by
  obtain ⟨a1, a2, a3⟩ := a
  refine ⟨a1.const_mul c, a2.const_mul c, ?_⟩
  rw [integral_const_mul, integral_const_mul]
  have e : c * ∫ x, F x ∂μ₁ - c * ∫ x, G x ∂μ₀ - c * N * D = c * (∫ x, F x ∂μ₁ - ∫ x, G x ∂μ₀ - N * D) := by ring
  rw [e, abs_mul, abs_of_nonneg c0, mul_assoc]
  exact mul_le_mul_of_nonneg_left a3 c0

variable [Nontrivial E] (P : Measure Bool) [IsProbabilityMeasure P] {S lam σ' : ℝ} {K : ℕ}

/-- The sum over all evaluations of a trajectory, as a function of the start, in the mean over the velocity, the choices and
the noises. -/
noncomputable def rd (L : E → ℝ) (P : Measure Bool) [IsProbabilityMeasure P] (S : ℝ) (K : ℕ) (σ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ θ, evs L σ f (xw ra rT S K θ.2.1) θ.2.2 (x, θ.1) ∂nu E P

/-- The noise shift of the sum over all evaluations, from the noise shift of the records. -/
theorem rd_shift (h : Tame L m b M Γ γ) (p1 : P.real {true} = 1 / 2) (p2 : P.real {false} = 1 / 2) (S0 : 0 < S) (K0 : 0 < K)
    (t1 : S / K ≤ 1) (l0 : 0 ≤ lam) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x)
    (H : ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r, 0 ≤ r → r ≤ 1 →
      Nr μ₁ μ₀ D δ (rc L ra rT P S K σ n o r f) (rc L ra rT P S K σ' n o r f) 1) :
    Nr μ₁ μ₀ D δ (rd L P S K σ f) (rd L P S K σ' f) ((5 * K + 1) / 4) := by
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have t0 : 0 < S / K := by positivity
  have hl : ∀ n : ℕ, n + 1 ≤ K → ((n + 1 : ℕ) : ℝ) * (S / K) ≤ S := fun n hn => by
    have : ((n + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hn
    calc ((n + 1 : ℕ) : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right this t0.le
      _ = S := by field_simp
  have A : ∀ n : ℕ, n + 1 ≤ K → (∀ x, Integrable (Xs L σ (S / K) f x (n + 1)) (nu E P)) ∧
      (∀ x, Integrable (Xs L σ' (S / K) f x (n + 1)) (nu E P)) ∧
      Nr μ₁ μ₀ D δ (fun x => ∫ θ, Xs L σ (S / K) f x (n + 1) θ ∂nu E P) (fun x => ∫ θ, Xs L σ' (S / K) f x (n + 1) θ ∂nu E P)
        (1 + 5 / 4 * n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have a := fun x => mean_first (σ := σ) P h p1 p2 t0 t1 S0.le l0 mf hf x
      have b := fun x => mean_first (σ := σ') P h p1 p2 t0 t1 S0.le l0 mf hf x
      refine ⟨fun x => (a x).1, fun x => (b x).1, ?_⟩
      have c := ((H 0 none (by simp) (1 / 2) (by norm_num) (by norm_num)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
        ((H 0 none (by simp) 0 le_rfl zero_le_one).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have e : (1 : ℝ) + 5 / 4 * ((0 : ℕ) : ℝ) = 1 / 2 * 1 + 1 / 2 * 1 := by norm_num
      rw [e]
      simp only [zero_add, (a _).2, (b _).2]
      exact c
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have a := fun x => mean_next (σ := σ) P h p1 p2 t0 t1 l0 mf hf (hl n (by omega)) x (i1 x)
      have b := fun x => mean_next (σ := σ') P h p1 p2 t0 t1 l0 mf hf (hl n (by omega)) x (i2 x)
      refine ⟨fun x => (a x).1, fun x => (b x).1, ?_⟩
      have q : (0 : ℝ) ≤ 1 / 4 := by norm_num
      have g := fun i => H n (some i) (by simpa using (by omega : n + 1 ≤ K))
      have c := i3.add (((((g true 0 le_rfl zero_le_one).smul q).add ((g false 0 le_rfl zero_le_one).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 2))).add ((g true (1 / 2) (by norm_num) (by norm_num)).smul q)).add
          ((g false (1 / 2) (by norm_num) (by norm_num)).smul q))
      have e : (1 : ℝ) + 5 / 4 * ((n + 1 : ℕ) : ℝ) = 1 + 5 / 4 * n + (1 / 4 * 1 + 1 / 2 * 1 + 1 / 4 * 1 + 1 / 4 * 1) := by
        push_cast; ring
      rw [e]
      simp only [(a _).2, (b _).2]
      exact c
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  obtain ⟨i1, i2, i3⟩ := A n le_rfl
  have a := fun x => mean_last (σ := σ) P h p1 p2 t0 t1 l0 mf hf (hl n le_rfl) x (i1 x)
  have b := fun x => mean_last (σ := σ') P h p1 p2 t0 t1 l0 mf hf (hl n le_rfl) x (i2 x)
  have c := i3.add ((H n (some false) (by simp) 0 le_rfl zero_le_one).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have e : (5 * ((n + 1 : ℕ) : ℝ) + 1) / 4 = 1 + 5 / 4 * n + 1 / 2 * 1 := by push_cast; ring
  rw [e]
  have r1 : rd L P S (n + 1) σ f = fun x => ∫ θ, Xs L σ (S / (n + 1 : ℕ)) f x (n + 1) θ ∂nu E P +
      1 / 2 * rc L ra rT P S (n + 1) σ n (some false) 0 f x := funext a
  have r2 : rd L P S (n + 1) σ' f = fun x => ∫ θ, Xs L σ' (S / (n + 1 : ℕ)) f x (n + 1) θ ∂nu E P +
      1 / 2 * rc L ra rT P S (n + 1) σ' n (some false) 0 f x := funext b
  rw [r1, r2]
  exact c

/-- The mean number of score evaluations of a trajectory of RDKD is `(5K + 1)/4`, from every start. -/
theorem rd_one (h : Tame L m b M Γ γ) (p1 : P.real {true} = 1 / 2) (p2 : P.real {false} = 1 / 2) (S0 : 0 < S) (K0 : 0 < K)
    (t1 : S / K ≤ 1) (σ : ℝ) (x : E) : rd L P S K σ (fun _ => 1) x = (5 * K + 1) / 4 := by
  have r1 : ∀ n o r, rc L ra rT P S K σ n o r (fun _ => 1) = fun _ => 1 := fun n o r => by
    funext y
    rw [rc, integral_const, probReal_univ, one_smul]
  have a := (rd_shift (μ₁ := Measure.dirac x) (μ₀ := 0) (D := 1) (δ := 0) (σ := σ) (σ' := σ) (lam := 0) P h p1 p2 S0 K0 t1 le_rfl
    measurable_const (fun x => by rw [wt, zero_mul, exp_zero, abs_one]) fun n o _ r _ _ => by
      rw [r1]; exact ⟨integrable_const _, integrable_zero_measure, by simp⟩).2.2
  rw [integral_dirac, integral_zero_measure, mul_zero, sub_zero, mul_one] at a
  exact sub_eq_zero.mp (abs_nonpos_iff.mp a)

end shift

local notation "nn" => (cod E : ℝ)

variable {S Sg lam : ℝ}

/-- **The mean over all score evaluations of RDKD** (`prop:noisy-scheme`(iv)). The stationary laws are those of
`NmixCases.rdkd_scheme`. The sum of `f` over all score evaluations of a trajectory, divided by the mean number `(5K + 1)/4` of
evaluations, has the noise shift `(13/16) η Cov(f, L)`, uniformly in the noise level and in `f`. -/
theorem rdkd_reads (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L ra rT S K σ (coin (1 / 2))) (wt lam) C ρ M' (μ K σ) ∧
        ∀ x, rd L (coin (1 / 2)) S K σ (fun _ => 1) x = (5 * K + 1) / 4) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |(∫ x, rd L (coin (1 / 2)) S K σ f x ∂μ K σ) / ((5 * K + 1) / 4) -
            (∫ x, rd L (coin (1 / 2)) S K 0 f x ∂μ K 0) / ((5 * K + 1) / 4) -
          (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f)| ≤ ε * (S / K) ^ 2 := by
  haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, a', h1, e2, e3, h3, h4⟩ := rdkd_scheme hrot h hD S0 Sg0 l0
  have p1 := (coin_true (p := 1 / 2) (by norm_num)).1
  have p2 : (coin (1 / 2)).real {false} = 1 / 2 := by
    rw [(coin_true (p := 1 / 2) (by norm_num)).2 (by norm_num)]; norm_num
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge S
  have T1 : ∀ K : ℕ, max K₂ 1 ≤ K → 0 < K ∧ S / K ≤ 1 := fun K hK => by
    have k2 : K₂ ≤ K := (le_max_left _ _).trans hK
    have k0 : 0 < K := (le_max_right _ _).trans hK
    refine ⟨k0, ?_⟩
    rw [div_le_one (by exact_mod_cast k0)]
    exact hK₂.trans (by exact_mod_cast k2)
  refine ⟨C, ρ, M', max K₀ (max K₂ 1), μ, fun K hK σ σ0 σ1 => ⟨(h1 K ((le_max_left _ _).trans hK) σ σ0 σ1).1, fun x => ?_⟩,
    fun ε ε0 => ?_⟩
  · obtain ⟨K0, t1⟩ := T1 K ((le_max_right _ _).trans hK)
    exact rd_one _ h p1 p2 S0 K0 t1 σ x
  obtain ⟨K₁, H⟩ := h4 ε ε0
  refine ⟨max (max K₁ K₀) (max K₂ 1), fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have k1 : K₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have k0 : K₀ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  obtain ⟨K0, t1⟩ := T1 K ((le_max_right _ _).trans hK)
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have t0 : 0 ≤ S / K := by positivity
  have I : ∀ σ', 0 ≤ σ' → σ' ≤ Sg → ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r, 0 ≤ r → r ≤ 1 →
      Integrable (rc L ra rT (coin (1 / 2)) S K σ' n o r f) (μ K σ') := by
    intro σ' s0 s1 n o hn r r0 r1
    have hn' : ((n + o.toList.length : ℕ) : ℝ) * (S / K) ≤ S := by
      have q : ((n + o.toList.length : ℕ) : ℝ) ≤ K := by exact_mod_cast hn
      calc ((n + o.toList.length : ℕ) : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right q t0
        _ = S := by field_simp
    obtain ⟨b1, b2⟩ := rc_bd (α := ra) (T := rT) (P := coin (1 / 2)) h stp_rdkd σ' t0 t1 (mul_nonneg t0 r0)
      (mul_le_one₀ t1 r0 r1) hn' l0.le mf hf
    exact ((h1 K k0 σ' s0 s1).1.int.const_mul (exp (lam * (S + 2)))).mono' b1.aestronglyMeasurable
      (.of_forall fun x => (b2 x).2)
  have R := (rd_shift (μ₁ := μ K σ) (μ₀ := μ K 0) (D := (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f))
    (δ := ε * (S / K) ^ 2) (σ := σ) (σ' := 0) _ h p1 p2 S0 K0 t1 l0.le mf hf fun n o hn r r0 r1 =>
      ⟨I σ σ0 σ1 n o hn r r0 r1, I 0 le_rfl Sg0 n o hn r r0 r1, by
        rw [one_mul, one_mul]; exact H K k1 σ σ0 σ1 n o hn r r0 r1 f mf hf⟩).2.2
  have N0 : (0 : ℝ) < (5 * K + 1) / 4 := by positivity
  generalize (5 * (K : ℝ) + 1) / 4 = N at R N0 ⊢
  generalize (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f) = D at R ⊢
  generalize ∫ x, rd L (coin (1 / 2)) S K σ f x ∂μ K σ = A at R ⊢
  generalize ∫ x, rd L (coin (1 / 2)) S K 0 f x ∂μ K 0 = B at R ⊢
  have e : A / N - B / N - D = (A - B - N * D) / N := by field_simp
  rw [e, abs_div, abs_of_pos N0, div_le_iff₀ N0]
  exact R.trans (le_of_eq (mul_comm _ _))

end RTS.NmixReads
