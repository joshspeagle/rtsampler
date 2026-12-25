import RTS.Directional.PoissonEquation.KineticDerivativesAllTimes

/-!
# The sum of the decaying expectations (paper: `lem:poisson`)

For a smooth test function `g` with derivatives of small exponential growth, `Ex g m` tends to a
constant `avg n g` with all its derivatives, geometrically in the time `m / n`. The normalized sum
`pot n g` has derivatives bounded uniformly in `n`, and one step changes it by about `-(g - avg n g)/n`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.ChainPoisson

open ShiftedNoise KineticChain ChainBounds ChainSmooth Schedules ChainDecay DerivNorm ChainDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {γ : ℝ}
  {V : E × E → ℝ} {κ K θ₀ Cv : ℝ} {n₀ : ℕ} {Γ : Set E}

/-- Smooth functions whose derivatives grow more slowly than `exp (θ V)` for every `θ > 0`. -/
def Cls (V : E × E → ℝ) (f : E × E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ A, 0 ≤ A ∧ ∀ z, dn k f z ≤ A * exp (θ * V z)

/-- The assumptions on the force: smooth with bounded derivatives, a Lyapunov function, and
translations that leave the force unchanged and make the sublevel sets of `V` bounded. -/
structure Sys (s : E → E) (S : ℕ → ℝ) (γ : ℝ) (V : E × E → ℝ) (κ K θ₀ Cv : ℝ) (n₀ : ℕ)
    (Γ : Set E) : Prop where
  force : Force s S
  fric : 0 < γ
  lyap : Lyap s γ V κ K θ₀ Cv n₀
  inv : InvF Γ s
  recur : Rec Γ V
  grow : ∀ z, ‖z.2‖ ^ 2 + ‖s z.1‖ ^ 2 ≤ Cv * (1 + V z)

theorem Cls.gr {f : E × E → ℝ} (hf : Cls V f) {θ : ℝ}
    (h : 0 < θ) : ∃ A, 0 ≤ A ∧ Gr V θ A f := by
  obtain ⟨A, A0, hA⟩ := hf.2 0 θ h
  exact ⟨A, A0, hf.1.continuous.measurable, fun z => (norm_le_dn 0 f z).trans (hA z)⟩

variable (s γ) in
/-- The limit of the expectations. -/
noncomputable def avg (n : ℕ) (g : E × E → ℝ) : ℝ := limUnder atTop fun m => Ex s γ n g m 0

theorem size_decay (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ θ₀) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n ≥ n₀, ∀ (A : ℝ) (g : E × E → ℝ), Gr V θ A g → Inv Γ g →
      ∀ m z, |Ex s γ n g m z - avg s γ n g| ≤ C * A * ρ ^ (m / n) * exp (θ * V z) := by
  have cs := H.force.smooth.continuous
  have L := H.lyap
  obtain ⟨β, δ, β0, δ0, δ1, hc⟩ := contraction H.force H.fric L H.inv H.recur h0 h1
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  obtain ⟨W, hW⟩ : ∃ W : E × E → ℝ, W = fun z => exp (θ * V z) := ⟨_, rfl⟩
  have W1 : ∀ z, 1 ≤ W z := fun z => by rw [hW]; exact one_le_exp (mul_nonneg h0.le (L.nonneg z))
  have gW : Gr V θ 1 W := ⟨by rw [hW]; have := L.cont.measurable; fun_prop, fun z => by
    rw [hW, one_mul, abs_of_pos (exp_pos _)]⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 + β * (B * W 0) + β * W 0 := ⟨_, rfl⟩
  have C'0 : 0 ≤ C' := by rw [hC']; have := W1 0; positivity
  refine ⟨B / β * (C' + 2 + β + β * W 0), 1 - δ, by have := W1 0; positivity, by linarith, by linarith, ?_⟩
  intro n hn A g hg gΓ
  have A0 := hg.nonneg
  have n0 : 0 < n := by have := L.n2; omega
  have ρ0 : 0 ≤ 1 - δ := by linarith
  -- weighted oscillation
  have osc : ∀ j r, ∀ z z', |Ex s γ n g (j * n + r) z - Ex s γ n g (j * n + r) z'| ≤
      ((1 - δ) ^ j * (A * B / β)) * (2 + β * W z + β * W z') := by
    intro j r
    induction j with
    | zero =>
      intro z z'
      have a1 := (Ex_le cs L hn h0.le h1 hg r).2 z
      have a2 := (Ex_le cs L hn h0.le h1 hg r).2 z'
      rw [← hB] at a1 a2
      rw [zero_mul, zero_add, pow_zero, one_mul]
      refine (abs_sub _ _).trans ((add_le_add a1 a2).trans ?_)
      have e : A * B / β * (2 + β * W z + β * W z') = A * B / β * 2 + (A * B * W z + A * B * W z') := by
        field_simp; ring
      rw [e, hW]
      have : 0 ≤ A * B / β * 2 := by positivity
      linarith
    | succ j ih =>
      have e : ∀ z, Ex s γ n g ((j + 1) * n + r) z = Ex s γ n (Ex s γ n g (j * n + r)) n z := fun z => by
        rw [← semigroup cs L hn h0.le h1 hg]; congr 1; ring
      intro z z'
      rw [e, e]
      have := hc n hn (Ex s γ n g (j * n + r)) ((1 - δ) ^ j * (A * B / β)) (by positivity)
        (measurable_Ex cs hg.1 _) (Ex_inv H.inv gΓ n _) (by rw [hW] at ih; exact ih) z z'
      rw [hW]
      refine this.trans (le_of_eq ?_)
      rw [pow_succ]; ring
  have osc' : ∀ m z z', |Ex s γ n g m z - Ex s γ n g m z'| ≤
      ((1 - δ) ^ (m / n) * (A * B / β)) * (2 + β * W z + β * W z') := fun m z z' => by
    have := osc (m / n) (m % n) z z'
    rwa [Nat.div_add_mod' m n] at this
  -- the expectations from the origin converge
  have cau : ∀ m l, |Ex s γ n g (l + m) 0 - Ex s γ n g m 0| ≤ (1 - δ) ^ (m / n) * (A * B / β) * C' := by
    intro m l
    have gm := Ex_le cs L hn h0.le h1 hg m
    have gc : Gr V θ |Ex s γ n g m 0| fun _ => Ex s γ n g m 0 := ⟨measurable_const, fun z => by
      have := mul_le_mul_of_nonneg_left (W1 z) (abs_nonneg (Ex s γ n g m 0))
      rw [hW] at this; linarith⟩
    rw [semigroup cs L hn h0.le h1 hg]
    have e := Ex_sub (hs := cs) L hn h0.le h1 gm gc l 0
    rw [Ex_const] at e
    rw [← e]
    have q0 : 0 ≤ (1 - δ) ^ (m / n) * (A * B / β) := by positivity
    have om := osc' m
    generalize (1 - δ) ^ (m / n) * (A * B / β) = q at q0 om ⊢
    have i1 := integrable_pth cs L hn h0.le h1 gW 0 l
    have i2 : Integrable (fun o => q * (2 + β * W (pth s γ (1 / n) 0 l o) + β * W 0)) (PN E) :=
      ((((integrable_const 2).add (i1.const_mul β))).add (integrable_const _)).const_mul q
    calc _ ≤ ∫ o, q * (2 + β * W (pth s γ (1 / n) 0 l o) + β * W 0) ∂PN E :=
          norm_integral_le_of_norm_le (μ := PN E)
            (f := fun o => Ex s γ n g m (pth s γ (1 / n) 0 l o) - Ex s γ n g m 0) i2
            (.of_forall fun o => om _ _)
      _ = q * (2 + β * Ex s γ n W l 0 + β * W 0) := by
          have j1 : Integrable (fun o => 2 + β * W (pth s γ (1 / n) 0 l o)) (PN E) :=
            (integrable_const 2).add (i1.const_mul β)
          rw [integral_const_mul, integral_add j1 (integrable_const _),
            integral_add (integrable_const 2) (i1.const_mul β), integral_const_mul]
          simp [Ex]
      _ ≤ _ := by
          have := (Ex_le cs L hn h0.le h1 gW l).2 0
          rw [← hB, one_mul] at this
          have := (le_abs_self _).trans this
          have w : exp (θ * V 0) = W 0 := by rw [hW]
          rw [w] at this
          rw [hC']; gcongr
  have ten : Tendsto (fun m : ℕ => (1 - δ) ^ (m / n) * (A * B / β) * C') atTop (𝓝 0) := by
    have t1 : Tendsto (fun m : ℕ => m / n) atTop atTop := Nat.tendsto_div_const_atTop n0.ne'
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 (by linarith)).comp t1).mul_const
      (A * B / β)).mul_const C'
    simpa using this
  have cs' : CauchySeq fun m => Ex s γ n g m 0 := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (ten.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun m hm => ?_⟩
    have := cau N (m - N)
    rw [Nat.sub_add_cancel hm] at this
    rw [Real.dist_eq]; exact this.trans_lt hN
  have lim : Tendsto (fun m => Ex s γ n g m 0) atTop (𝓝 (avg s γ n g)) := cs'.tendsto_limUnder
  intro m z
  have c0 : |avg s γ n g - Ex s γ n g m 0| ≤ (1 - δ) ^ (m / n) * (A * B / β) * C' := by
    refine le_of_tendsto (((lim.comp (tendsto_add_atTop_nat m)).sub_const _).abs)
      (.of_forall fun l => cau m l)
  have q0 : 0 ≤ (1 - δ) ^ (m / n) * (A * B / β) := by positivity
  have o := osc' m z 0
  have w : exp (θ * V z) = W z := by rw [hW]
  rw [w]
  calc _ ≤ |Ex s γ n g m z - Ex s γ n g m 0| + |avg s γ n g - Ex s γ n g m 0| := by
        rw [abs_sub_comm (avg s γ n g)]; exact abs_sub_le _ _ _
    _ ≤ (1 - δ) ^ (m / n) * (A * B / β) * (C' + 2 + β * W z + β * W 0) := by linarith
    _ ≤ (1 - δ) ^ (m / n) * (A * B / β) * ((C' + 2 + β + β * W 0) * W z) := by
        refine mul_le_mul_of_nonneg_left ?_ q0
        have a1 := W1 z
        have a0 := W1 0
        have : 0 ≤ (C' + 2 + β * W 0) * (W z - 1) := mul_nonneg (by positivity) (by linarith)
        nlinarith
    _ = _ := by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dn_const [NormedSpace ℝ E] (k : ℕ) (r : ℝ) (w : E × E) : dn k (fun _ : E × E => r) w = |r| := by
  rw [dn, sum_range_succ']
  have : ∀ j, ‖iteratedFDeriv ℝ (j + 1) (fun _ : E × E => r) w‖ = 0 := fun j => by
    rw [iteratedFDeriv_succ_const]; simp
  simp [this]

/-- All derivatives decay, with constants that do not depend on the step. -/
theorem deriv_decay (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {g : E × E → ℝ} (hg : Cls V g) (gΓ : Inv Γ g)
    (k : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : 4 * θ ≤ θ₀) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n ≥ n₀, ∀ m, ContDiff ℝ ∞ (Ex s γ n g m) ∧
      ∀ z, dn k (fun z => Ex s γ n g m z - avg s γ n g) z ≤ C * ρ ^ (m / n) * exp (θ * V z) := by
  have cs := H.force.smooth.continuous
  have L := H.lyap
  have h1' : θ ≤ θ₀ := by linarith
  obtain ⟨A, A0, hA⟩ := hg.gr h0
  obtain ⟨C, ρ, C0, ρ0, ρ1, hC⟩ := size_decay H h0 h1'
  obtain ⟨C₁, C10, hm⟩ := dn_merge E H.force H.fric L k
  obtain ⟨C₂, C20, hk⟩ := dn_keep E H.force H.fric L k
  choose a a0 ha using fun i => hg.2 i θ h0
  obtain ⟨M, hM⟩ : ∃ M, M = A * exp (θ * V 0) + C * A * exp (θ * V 0) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have av : ∀ n ≥ n₀, |avg s γ n g| ≤ M := fun n hn => by
    have q := hC n hn A g hA gΓ 0 0
    have q0 : Ex s γ n g 0 0 = g 0 := by simp [Ex, pth]
    rw [q0, Nat.zero_div, pow_zero, mul_one] at q
    have := hA.2 0
    have t := abs_sub_abs_le_abs_sub (avg s γ n g) (g 0)
    rw [abs_sub_comm] at t
    rw [hM]; linarith
  refine ⟨C₂ * (a k + 1) + M + C₁ * (C * A) / ρ, ρ, by have := a0 k; positivity, ρ0, ρ1, ?_⟩
  intro n hn m
  have n0 : 0 < n := by have := L.n2; omega
  rcases lt_or_ge m n with h | h
  · obtain ⟨c1, c2⟩ := hk n hn m h.le θ h0.le h1 a g hg.1 ha
    refine ⟨c1, fun z => ?_⟩
    have W1 : 1 ≤ exp (θ * V z) := one_le_exp (mul_nonneg h0.le (L.nonneg z))
    refine (dn_sub c1 contDiff_const k z).trans ?_
    rw [dn_const, Nat.div_eq_of_lt h, pow_zero, mul_one]
    have a1 := c2 z
    have a2 := av n hn
    have a3 : 0 ≤ C₁ * (C * A) / ρ * exp (θ * V z) := by positivity
    have a4 := mul_le_mul_of_nonneg_left W1 M0
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have gm := Ex_le cs L hn h0.le h1' hA m
    have G : Gr V θ (C * A * ρ ^ (m / n)) fun z => Ex s γ n g m z - avg s γ n g :=
      ⟨gm.1.sub_const _, fun z => hC n hn A g hA gΓ m z⟩
    obtain ⟨c1, c2⟩ := hm n hn θ h0.le (by linarith) _ _ G
    have gc : Gr V θ |avg s γ n g| fun _ => avg s γ n g := ⟨measurable_const, fun z => by
      have := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg h0.le (L.nonneg z)))
        (abs_nonneg (avg s γ n g))
      linarith⟩
    have e : Ex s γ n (fun z => Ex s γ n g m z - avg s γ n g) n =
        fun z => Ex s γ n g (n + m) z - avg s γ n g := by
      funext z
      rw [Ex_sub (hs := cs) L hn h0.le h1' gm gc, Ex_const, ← semigroup cs L hn h0.le h1' hA]
    rw [e] at c1 c2
    refine ⟨?_, fun z => (c2 z).trans ?_⟩
    · have := c1.add (contDiff_const (c := avg s γ n g))
      simpa using this
    · rw [Nat.add_div_left m n0, pow_succ]
      have a1 : 0 ≤ (C₂ * (a k + 1) + M) * (ρ ^ (m / n) * ρ) * exp (θ * V z) := by
        have := a0 k; positivity
      have e2 : C₁ * (C * A) / ρ * (ρ ^ (m / n) * ρ) * exp (θ * V z) =
          C₁ * (C * A * ρ ^ (m / n) * exp (θ * V z)) := by field_simp
      rw [add_mul, add_mul, e2]
      linarith

theorem geom_blocks {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {n : ℕ} (hn : 0 < n) (q : ℕ) :
    ∑ m ∈ range (n * q), ρ ^ (m / n) ≤ n * (1 / (1 - ρ)) := by
  have e : ∑ m ∈ range (n * q), ρ ^ (m / n) = n * ∑ i ∈ range q, ρ ^ i := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      rw [sum_congr rfl fun i hi => by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (mem_range.mp hi), add_zero]]
      simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_pos h0 q]

variable (s γ) in
/-- The normalized sum of the centered expectations, up to time `n`. -/
noncomputable def pot (n : ℕ) (g : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ m ∈ range (n * n), (1 / (n : ℝ)) • (Ex s γ n g m z - avg s γ n g)

theorem pot_bound (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {g : E × E → ℝ} (hg : Cls V g) (gΓ : Inv Γ g)
    (k : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : 4 * θ ≤ θ₀) : ∃ C, 0 ≤ C ∧ ∀ n ≥ n₀,
      ContDiff ℝ ∞ (pot s γ n g) ∧ ∀ z, dn k (pot s γ n g) z ≤ C * exp (θ * V z) := by
  obtain ⟨C, ρ, C0, ρ0, ρ1, hC⟩ := deriv_decay H hg gΓ k h0 h1
  have p : 0 < 1 - ρ := by linarith
  refine ⟨C * (1 / (1 - ρ)), by positivity, fun n hn => ?_⟩
  have n0 : 0 < n := by have := H.lyap.n2; omega
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have c1 : ∀ m, ContDiff ℝ ∞ fun z => Ex s γ n g m z - avg s γ n g := fun m =>
    (hC n hn m).1.sub contDiff_const
  have c2 : ∀ m, ContDiff ℝ ∞ fun z => (1 / (n : ℝ)) • (Ex s γ n g m z - avg s γ n g) := fun m =>
    (c1 m).const_smul (1 / (n : ℝ))
  refine ⟨ContDiff.sum fun m _ => c2 m, fun z => ?_⟩
  refine (dn_sum (range (n * n)) (fun m _ => c2 m) k z).trans ?_
  calc _ ≤ ∑ m ∈ range (n * n), 1 / (n : ℝ) * (C * ρ ^ (m / n) * exp (θ * V z)) := by
        refine sum_le_sum fun m _ => ?_
        rw [dn_smul (c1 m), abs_of_pos (by positivity)]
        gcongr; exact (hC n hn m).2 z
    _ = 1 / n * C * exp (θ * V z) * ∑ m ∈ range (n * n), ρ ^ (m / n) := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    _ ≤ 1 / n * C * exp (θ * V z) * (n * (1 / (1 - ρ))) := by
        gcongr; exact geom_blocks ρ0 ρ1 n0 n
    _ = _ := by field_simp

/-- One step changes `pot` by minus the centered test function, up to a geometrically small term. -/
theorem pot_step (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {g : E × E → ℝ} (hg : Cls V g) (gΓ : Inv Γ g)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ θ₀) : ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n ≥ n₀, ∀ z,
      |n * (Ex s γ n (pot s γ n g) 1 z - pot s γ n g z) + (g z - avg s γ n g)| ≤
        C * ρ ^ n * exp (θ * V z) := by
  have cs := H.force.smooth.continuous
  have L := H.lyap
  obtain ⟨A, A0, hA⟩ := hg.gr h0
  obtain ⟨C, ρ, C0, ρ0, ρ1, hC⟩ := size_decay H h0 h1
  refine ⟨C * A, ρ, by positivity, ρ0, ρ1, fun n hn z => ?_⟩
  have n0 : 0 < n := by have := L.n2; omega
  have n0' : (n : ℝ) ≠ 0 := by positivity
  have i1 : ∀ m, Integrable (fun o => Ex s γ n g m (pth s γ (1 / n) z 1 o)) (PN E) := fun m =>
    integrable_pth cs L hn h0.le h1 (Ex_le cs L hn h0.le h1 hA m) z 1
  have e1 : Ex s γ n (pot s γ n g) 1 z =
      ∑ m ∈ range (n * n), (1 / (n : ℝ)) • (Ex s γ n g (m + 1) z - avg s γ n g) := by
    have q := integral_finsetSum (μ := PN E) (range (n * n))
      (f := fun m o => (1 / (n : ℝ)) • (Ex s γ n g m (pth s γ (1 / n) z 1 o) - avg s γ n g))
      fun m _ => ((i1 m).sub (integrable_const _)).smul (1 / (n : ℝ))
    refine Eq.trans q ?_
    refine sum_congr rfl fun m _ => ?_
    have a : Ex s γ n g (m + 1) z = ∫ o, Ex s γ n g m (pth s γ (1 / n) z 1 o) ∂PN E := by
      rw [add_comm]; exact semigroup cs L hn h0.le h1 hA 1 m z
    change ∫ o, (1 / (n : ℝ)) • (Ex s γ n g m (pth s γ (1 / n) z 1 o) - avg s γ n g) ∂PN E =
      (1 / (n : ℝ)) • (Ex s γ n g (m + 1) z - avg s γ n g)
    rw [integral_smul, integral_sub (i1 m) (integrable_const _), a]
    simp
  have e2 : Ex s γ n (pot s γ n g) 1 z - pot s γ n g z = (1 / (n : ℝ)) * (Ex s γ n g (n * n) z - g z) := by
    rw [e1, pot, ← sum_sub_distrib]
    have : ∀ m, (1 / (n : ℝ)) • (Ex s γ n g (m + 1) z - avg s γ n g) -
        (1 / (n : ℝ)) • (Ex s γ n g m z - avg s γ n g) =
        (1 / (n : ℝ)) * Ex s γ n g (m + 1) z - (1 / (n : ℝ)) * Ex s γ n g m z := fun m => by
      simp only [smul_eq_mul]; ring
    simp only [this]
    rw [sum_range_sub fun m => (1 / (n : ℝ)) * Ex s γ n g m z]
    have : Ex s γ n g 0 z = g z := by simp [Ex, pth]
    rw [this]; ring
  have := hC n hn A g hA gΓ (n * n) z
  rw [Nat.mul_div_cancel _ n0] at this
  rw [e2]
  convert this using 2
  field_simp; ring

end RTS.ChainPoisson
