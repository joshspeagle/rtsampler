import RTS.Concentration.UnequalScales.LawOfTheState
import RTS.Concentration.UnequalScales.PassLimit

/-!
# The group averages of the sampler follow the recursion

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The dimension `D j` tends to infinity along a filter, and the fractions of the groups tend to `p` (`Fractions`).

`conv`: for every `n` the group averages of the state after `n` passes tend in probability to the `n`-th iterate of the map `next`. The proof goes by
induction over `n`: the averages after a pass are a continuous function of numbers that converge in probability (`conv_step`). These numbers contain the averages
of the products of the state with the normal vectors, and they tend to zero because the averages of the state are bounded in probability.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open RTS.CoordProb RTS.CoordPath

namespace RTS.UnequalScales

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The dimensions `D j` tend to infinity, and the fraction of the coordinates in the group `g` tends to `p g`. -/
structure Fractions (m : Groups ι) {J : Type*} (l : Filter J) (D : J → ℕ) (grp : ∀ j, Fin (D j) → ι) : Prop where
  dim : Tendsto D l atTop
  frac : ∀ g, Tendsto (fun j => ((Finset.univ.filter fun i => grp j i = g).card : ℝ) / D j) l (𝓝 (m.p g))

/-- The space of the positions in dimension `d`. -/
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {m : Groups ι} {J : Type*} {l : Filter J} {D : J → ℕ} {grp : ∀ j, Fin (D j) → ι}

/-! ### The start -/

theorem small_start (H : Fractions m l D grp) : Small l (fun j => normalDraws (V (D j))) fun j q => mo (grp j) q - (m.p, 0, m.p) := by
  have sq : ∀ g, Small l (fun j => stdGaussian (V (D j))) fun j ζ => av (grp j) ζ ζ g - m.p g := fun g => small_squares H.dim g (H.frac g)
  have a := fun g => small_fst (β := fun j => stdGaussian (V (D j))) (sq g)
  have b := fun g => small_products H.dim (T := fun j => V (D j)) (U := fun j ζ => ζ) (fun j => measurable_id) g (tight_of_small (sq g))
  have c := fun g => small_snd (α := fun j => stdGaussian (V (D j))) (sq g)
  have a' : Small l (fun j => (stdGaussian (V (D j))).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.1 q.1 - m.p := small_pi a
  have b' : Small l (fun j => (stdGaussian (V (D j))).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.1 q.2 := small_pi b
  have c' : Small l (fun j => (stdGaussian (V (D j))).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.2 q.2 - m.p := small_pi c
  have k := small_prodMk a' (small_prodMk b' c')
  refine k.of_le (.of_forall fun j q => ?_)
  have e : mo (grp j) q - (m.p, 0, m.p) = (av (grp j) q.1 q.1 - m.p, av (grp j) q.1 q.2, av (grp j) q.2 q.2 - m.p) :=
    Prod.ext rfl (Prod.ext (sub_zero _) rfl)
  rw [e]

theorem conv_zero (H : Fractions m l D grp) : Small l (fun j => startLaw m.l (grp j)) fun j s => mo (grp j) s - start m := by
  have k := (small_start H).cont (startFun_cont m)
  rw [startFun_lim] at k
  have k' : Small l (fun j => normalDraws (V (D j))) fun j q => mo (grp j) (startMap m.l (grp j) q) - start m :=
    k.of_le ((H.dim.eventually_gt_atTop 0).mono fun j hj q => by rw [mo_start m.l_pos hj])
  exact small_map (P := fun j => normalDraws (V (D j))) (T := fun j => startMap m.l (grp j)) (X := fun j s => mo (grp j) s - start m)
    (fun j => startMap_meas m.l (grp j)) (fun j => ((mo_meas (grp j)).sub_const _).norm) k'

/-! ### One pass -/

theorem tendsto_ratio (H : Fractions m l D grp) : Tendsto (fun j => (D j : ℝ) / (D j - 1) - 1) l (𝓝 0) := by
  have t : Tendsto (fun j => 1 / ((D j : ℝ) + -1)) l (𝓝 0) :=
    (tendsto_atTop_add_const_right l (-1 : ℝ) ((tendsto_natCast_atTop_atTop (R := ℝ)).comp H.dim)).const_div_atTop 1
  refine t.congr' ((H.dim.eventually_ge_atTop 2).mono fun j hj => ?_)
  have h2 : (2 : ℝ) ≤ D j := by exact_mod_cast hj
  have : (D j : ℝ) - 1 ≠ 0 := by linarith
  rw [← sub_eq_add_neg]; field_simp; ring

/-- The arguments of `nextN` converge if the averages of the state and of the products with the normal vectors converge. -/
theorem small_arg (H : Fractions m l D grp) {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)} {z : Moments ι}
    {W : ∀ j, Ω j → Moments ι} (hW : Small l P fun j ω => W j ω - z) {N : ∀ j, Ω j → Fin 6 → ι → ℝ}
    (hN : ∀ k g, Small l P fun j ω => N j ω k g - drawsLim m k g) :
    Small l P fun j ω => (((D j : ℝ) / (D j - 1), W j ω, N j ω) : Arg ι) - argLim m z := by
  have a : Small l P fun j _ => (D j : ℝ) / (D j - 1) - 1 := small_det (tendsto_ratio H)
  have b : Small l P fun j ω => N j ω - drawsLim m := small_pi fun k => small_pi fun g => hN k g
  exact small_prodMk a (small_prodMk hW b)

variable {h : ℝ} {z : Moments ι} {μ : ∀ j, Measure (State (V (D j)))}

theorem tight_mid (hμ : Small l μ fun j s => mo (grp j) s - z) (g : ι) : Tight l μ fun j s => av (grp j) (mid h s) (mid h s) g := by
  have c : Continuous fun w : Moments ι => midA (h, w) g := by unfold midA; fun_prop
  have k := hμ.cont c.continuousAt
  have t := tight_of_small k
  exact t.of_le (.of_forall fun j s => by rw [av_mid])

theorem tight_speed (hμ : Small l μ fun j s => mo (grp j) s - z) (g : ι) : Tight l μ fun j s => av (grp j) s.2 s.2 g := by
  have c : Continuous fun w : Moments ι => w.2.2 g := by fun_prop
  have k := hμ.cont c.continuousAt
  exact tight_of_small k

variable [∀ j, IsProbabilityMeasure (μ j)]

/-- The averages of the products with the error `ζ` of the score. -/
theorem small_errors (H : Fractions m l D grp) (hμ : Small l μ fun j s => mo (grp j) s - z) (g : ι) :
    (Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => av (grp j) (mid h q.1) q.2 g) ∧
    (Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.1.2 q.2 g) ∧
    Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.2 q.2 g - m.p g := by
  refine ⟨?_, ?_, ?_⟩
  · exact small_products H.dim (T := fun j => State (V (D j))) (U := fun j s => mid h s) (fun j => mid_meas h) g (tight_mid hμ g)
  · exact small_products H.dim (T := fun j => State (V (D j))) (U := fun j s => s.2) (fun j => measurable_snd) g (tight_speed hμ g)
  · exact small_snd (small_squares H.dim g (H.frac g))

/-- The averages after the step, before the refresh, are bounded in probability. -/
theorem tight_step (H : Fractions m l D grp) (h0 : 0 < h) (hz : (h, z) ∈ good m) (hc : ∑ g, z.2.2 g = 1)
    (hμ : Small l μ fun j s => mo (grp j) s - z) (g : ι) :
    (Tight l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q =>
      av (grp j) (step h (noisy (score m.l (grp j)) (sig m h) q.2) q.1).1 (step h (noisy (score m.l (grp j)) (sig m h) q.2) q.1).1 g) ∧
    Tight l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q =>
      av (grp j) (step h (noisy (score m.l (grp j)) (sig m h) q.2) q.1).2 (step h (noisy (score m.l (grp j)) (sig m h) q.2) q.1).2 g := by
  have hZ := Zt_lim h0 hz
  have s0 : 0 < spN m h (argLim m z) := by rw [spN_lim h0 hz hc]; exact root_pos h0.le
  have big : ∀ᶠ j in l, 2 ≤ D j := H.dim.eventually_ge_atTop 2
  have S0 : Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => mo (grp j) q.1 - z := small_fst hμ
  obtain ⟨N, hN⟩ : ∃ N : ∀ j, State (V (D j)) × V (D j) → Fin 6 → ι → ℝ,
    N = fun j q => ![av (grp j) (mid h q.1) q.2, av (grp j) q.1.2 q.2, av (grp j) q.2 q.2, 0, 0, m.p] := ⟨_, rfl⟩
  have zero : Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun _ _ => (0 : ℝ) := small_det tendsto_const_nhds
  have A : Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => (((D j : ℝ) / (D j - 1), mo (grp j) q.1, N j q) : Arg ι) - argLim m z := by
    refine small_arg H S0 fun k g => ?_
    obtain ⟨e0, e1, e2⟩ := small_errors (h := h) H hμ g
    rw [hN]
    match k with
    | 0 => refine e0.of_le (.of_forall fun j q => ?_); change ‖av (grp j) (mid h q.1) q.2 g - 0‖ ≤ _; rw [sub_zero]
    | 1 => refine e1.of_le (.of_forall fun j q => ?_); change ‖av (grp j) q.1.2 q.2 g - 0‖ ≤ _; rw [sub_zero]
    | 2 => exact e2
    | 3 => refine zero.of_le (.of_forall fun j q => ?_); change ‖(0 : ℝ) - 0‖ ≤ _; rw [sub_zero]
    | 4 => refine zero.of_le (.of_forall fun j q => ?_); change ‖(0 : ℝ) - 0‖ ≤ _; rw [sub_zero]
    | 5 => refine zero.of_le (.of_forall fun j q => ?_); change ‖m.p g - m.p g‖ ≤ _; rw [sub_self]
  have st := fun j (hj : 2 ≤ D j) (q : State (V (D j)) × V (D j)) =>
    (av_step m hj h0 (grp j) q.1 q.2 ((D j : ℝ) / (D j - 1), mo (grp j) q.1, N j q) rfl rfl (by rw [hN]; rfl) (by rw [hN]; rfl) (by rw [hN]; rfl)).2
  constructor
  · have c : ContinuousAt (fun q : Arg ι => (nextN m h q).1 g) (argLim m z) :=
      ((continuous_apply g).comp continuous_fst).continuousAt.comp (contAt_nextN hZ s0)
    have t := tight_of_small (A.cont c)
    exact t.of_le (big.mono fun j hj q => by rw [(st j hj q).2 g])
  · have t := tight_of_small (A.cont (contAt_vvN (g := g) hZ))
    exact t.of_le (big.mono fun j hj q => by rw [(st j hj q).1 g])

/-! ### Convergence under the joint law of three independent variables -/

/-- The order of the factors of a product measure. -/
theorem assoc_law {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (α : Measure A) (β : Measure B) (γ : Measure C)
    [SFinite α] [SFinite β] [SFinite γ] : (α.prod (β.prod γ)).map (fun q => ((q.1, q.2.1), q.2.2)) = (α.prod β).prod γ :=
  ((measurePreserving_prodAssoc α β γ).symm _).map_eq

section three

variable {A B C : J → Type*} [∀ j, MeasurableSpace (A j)] [∀ j, MeasurableSpace (B j)] [∀ j, MeasurableSpace (C j)]
  {α : ∀ j, Measure (A j)} {β : ∀ j, Measure (B j)} {γ : ∀ j, Measure (C j)} [∀ j, IsProbabilityMeasure (α j)] [∀ j, IsProbabilityMeasure (β j)]
  [∀ j, IsProbabilityMeasure (γ j)] {F : Type*} [SeminormedAddCommGroup F]

/-- Convergence in probability does not depend on the way in which the variables are grouped. -/
theorem small_assoc {X : ∀ j, (A j × B j) × C j → F} (h : Small l (fun j => ((α j).prod (β j)).prod (γ j)) X) :
    Small l (fun j => (α j).prod ((β j).prod (γ j))) fun j q => X j ((q.1, q.2.1), q.2.2) :=
  Small.comp (Ω := fun j => A j × (B j × C j)) (P := fun j => (α j).prod ((β j).prod (γ j))) h
    (T := fun j (q : A j × (B j × C j)) => ((q.1, q.2.1), q.2.2)) (fun j => by fun_prop) (.of_forall fun j => assoc_law _ _ _)

/-- Convergence of a function of the first two variables. -/
theorem small_first_two {X : ∀ j, A j × B j → F} (h : Small l (fun j => (α j).prod (β j)) X) :
    Small l (fun j => (α j).prod ((β j).prod (γ j))) fun j q => X j (q.1, q.2.1) := by
  have k := small_assoc (small_fst (β := γ) h)
  exact k

/-- Convergence of a function of the third variable. -/
theorem small_third {X : ∀ j, C j → F} (h : Small l γ X) : Small l (fun j => (α j).prod ((β j).prod (γ j))) fun j q => X j q.2.2 := by
  have k := small_snd (α := α) (small_snd (α := β) h)
  exact k

end three

/-! ### The averages after the pass -/

section after

variable (H : Fractions m l D grp) (h0 : 0 < h) (hz : (h, z) ∈ good m) (hc : ∑ g, z.2.2 g = 1) (hμ : Small l μ fun j s => mo (grp j) s - z)
include H h0 hz hc hμ

/-- All averages of the pass converge. -/
theorem small_pass : Small l (fun j => (μ j).prod (normalDraws (V (D j)))) fun j q =>
    (((D j : ℝ) / (D j - 1), mo (grp j) q.1, draws m (grp j) h q.1 q.2) : Arg ι) - argLim m z := by
  have S0 : Small l (fun j => (μ j).prod ((stdGaussian (V (D j))).prod (stdGaussian (V (D j))))) fun j q => mo (grp j) q.1 - z := by
    have k := small_fst (β := fun j => (stdGaussian (V (D j))).prod (stdGaussian (V (D j)))) hμ
    exact k
  refine small_arg (P := fun j => (μ j).prod ((stdGaussian (V (D j))).prod (stdGaussian (V (D j))))) H S0 fun k g => ?_
  obtain ⟨e0, e1, e2⟩ := small_errors (h := h) H hμ g
  obtain ⟨t3, t4⟩ := tight_step H h0 hz hc hμ g
  have ms := fun j => step_meas h (sig m h) (score_meas m.l (grp j))
  have e3 := small_products H.dim (T := fun j => State (V (D j)) × V (D j)) (ν := fun j => (μ j).prod (stdGaussian (V (D j))))
    (U := fun j q => (step h (noisy (score m.l (grp j)) (sig m h) q.2) q.1).1) (fun j => (ms j).fst) g t3
  have e4 := small_products H.dim (T := fun j => State (V (D j)) × V (D j)) (ν := fun j => (μ j).prod (stdGaussian (V (D j))))
    (U := fun j q => (step h (noisy (score m.l (grp j)) (sig m h) q.2) q.1).2) (fun j => (ms j).snd) g t4
  have s0 := small_first_two (γ := fun j => stdGaussian (V (D j))) e0
  have s1 := small_first_two (γ := fun j => stdGaussian (V (D j))) e1
  have s2 := small_first_two (γ := fun j => stdGaussian (V (D j))) e2
  have s3 := small_assoc e3
  have s4 := small_assoc e4
  have s5 := small_third (α := μ) (β := fun j => stdGaussian (V (D j))) (small_squares H.dim g (H.frac g))
  match k with
  | 0 => refine s0.of_le (.of_forall fun j q => ?_); change ‖av (grp j) (mid h q.1) q.2.1 g - 0‖ ≤ _; rw [sub_zero]
  | 1 => refine s1.of_le (.of_forall fun j q => ?_); change ‖av (grp j) q.1.2 q.2.1 g - 0‖ ≤ _; rw [sub_zero]
  | 2 => refine s2.of_le (.of_forall fun j q => ?_); change ‖av (grp j) q.2.1 q.2.1 g - m.p g‖ ≤ _; exact le_rfl
  | 3 =>
    refine s3.of_le (.of_forall fun j q => ?_)
    change ‖av (grp j) (step h (noisy (score m.l (grp j)) (sig m h) q.2.1) q.1).1 q.2.2 g - 0‖ ≤ _; rw [sub_zero]
  | 4 =>
    refine s4.of_le (.of_forall fun j q => ?_)
    change ‖av (grp j) (step h (noisy (score m.l (grp j)) (sig m h) q.2.1) q.1).2 q.2.2 g - 0‖ ≤ _; rw [sub_zero]
  | 5 => refine s5.of_le (.of_forall fun j q => ?_); change ‖av (grp j) q.2.2 q.2.2 g - m.p g‖ ≤ _; exact le_rfl

/-- The function `nextN` of these numbers converges to `next`. -/
theorem small_nextN : Small l (fun j => (μ j).prod (normalDraws (V (D j)))) fun j q =>
    nextN m h ((D j : ℝ) / (D j - 1), mo (grp j) q.1, draws m (grp j) h q.1 q.2) - next m h z := by
  have s0 : 0 < spN m h (argLim m z) := by rw [spN_lim h0 hz hc]; exact root_pos h0.le
  have c : ContinuousAt (nextN m h : Arg ι → Moments ι) (argLim m z) := contAt_nextN (Zt_lim h0 hz) s0
  have k := (small_pass H h0 hz hc hμ).cont c
  rw [nextN_lim h0 hz hc] at k
  exact k

set_option maxHeartbeats 1000000 in
/-- The squared length of the velocity in the refresh, divided by the dimension, converges to a positive number. -/
theorem small_spN : Small l (fun j => (μ j).prod (normalDraws (V (D j)))) fun j q =>
    spN m h ((D j : ℝ) / (D j - 1), mo (grp j) q.1, draws m (grp j) h q.1 q.2) - (1 + 2 * m.γr * h) := by
  have c : ContinuousAt (spN m h : Arg ι → ℝ) (argLim m z) := contAt_spN (Zt_lim h0 hz)
  have k := (small_pass H h0 hz hc hμ).cont c
  rw [spN_lim h0 hz hc] at k
  exact k

/-- The averages after a pass converge, as functions of the state before the pass and the normal vectors. They are the function `nextN` of the numbers in
`small_pass`, unless the refreshed velocity vanishes. -/
theorem small_next : Small l (fun j => (μ j).prod (normalDraws (V (D j)))) fun j q => mo (grp j) (passMap m h (grp j) q) - next m h z := by
  have nx := small_nextN H h0 hz hc hμ
  have sp := small_spN H h0 hz hc hμ
  intro ε hε
  have lim := (nx ε hε).add (sp 1 one_pos)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (.of_forall fun _ => zero_le)
    ((H.dim.eventually_ge_atTop 2).mono fun j hj => ?_)
  refine cover _ fun q hq hn => ?_
  have hq' : ε ≤ ‖mo (grp j) (passMap m h (grp j) q) - next m h z‖ := hq
  by_contra hs
  have hs' : ‖spN m h ((D j : ℝ) / (D j - 1), mo (grp j) q.1, draws m (grp j) h q.1 q.2) - (1 + 2 * m.γr * h)‖ < 1 := not_le.mp hs
  have ne : spN m h ((D j : ℝ) / (D j - 1), mo (grp j) q.1, draws m (grp j) h q.1 q.2) ≠ 0 := fun e => by
    have r0 : 0 ≤ 2 * m.γr * h := by have := m.γr_nonneg; positivity
    rw [e, zero_sub, norm_neg, Real.norm_of_nonneg (by linarith)] at hs'
    linarith
  have e : mo (grp j) (passMap m h (grp j) q) = nextN m h ((D j : ℝ) / (D j - 1), mo (grp j) q.1, draws m (grp j) h q.1 q.2) :=
    mo_pass m hj h0 (grp j) q.1 q.2 ne
  rw [e] at hq'
  exact hn hq'

/-- **One pass.** If the group averages of the state converge in probability to `z`, then those of the state after a pass converge to `next z`. -/
theorem conv_step : Small l (fun j => ((μ j).prod (normalDraws (V (D j)))).map (passMap m h (grp j))) fun j s => mo (grp j) s - next m h z :=
  small_map (P := fun j => (μ j).prod (normalDraws (V (D j)))) (T := fun j => passMap m h (grp j))
    (X := fun j (s : State (V (D j))) => mo (grp j) s - next m h z) (fun j => passMap_meas m h (grp j))
    (fun j => ((mo_meas (grp j)).sub_const _).norm) (small_next H h0 hz hc hμ)

end after

omit [∀ j, IsProbabilityMeasure (μ j)] in
/-- **The group averages follow the recursion.** For every number `n` of passes the averages of the state after `n` passes tend in probability to the
`n`-th iterate of `next`, as long as these iterates stay in the region where the map is smooth. -/
theorem conv (H : Fractions m l D grp) (h0 : 0 < h)
    (orb : ∀ n : ℕ, (h, (next m h)^[n] (start m)) ∈ good m ∧ ∑ g, ((next m h)^[n] (start m)).2.2 g = 1) (n : ℕ) :
    Small l (fun j => stateLaw m h (grp j) n) fun j s => mo (grp j) s - (next m h)^[n] (start m) := by
  induction n with
  | zero => exact conv_zero H
  | succ n ih =>
    have p : ∀ j, IsProbabilityMeasure (stateLaw m h (grp j) n) := fun j => stateLaw_prob m h (grp j) n
    have k := conv_step H h0 (orb n).1 (orb n).2 ih
    rw [Function.iterate_succ_apply']
    simp only [stateLaw_succ]
    exact k

end RTS.UnequalScales
