import RTS.Bias.RadialTargets.RegularTargets

/-!
# The density and the adjoint of the discrete chain to first order (paper: `prop:gc-source`, `lem:gc-identity`)

`src L l S x = E_u [φ(z_S) - φ(z_0)]` with the modifier `φ` of `thm:shadow` for the scheme `l`. The density `w_K = E_u e^{-W}` of `π T_K` satisfies
`(w_K - 1)/h² → src` at every point with a dominating function `A e^{B|x|}` (`dens_tendsto`, `dens_bound`), and the adjoint of `T_K` on a continuous
function `a` converges to `P a` (`adj_tendsto`, `adj_bound`). `weighted` turns such statements into convergence in `L¹(V π)`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace ContDiff

namespace RTS.BiasSource

open Sampler FlowSteps ShadowThm ShadowDensity ShadowWord ShadowMain BiasKernel BiasTame

theorem exp_sub_one (w : ℝ) : |exp w - 1| ≤ |w| * exp |w| := by
  have h1 := add_one_le_exp w
  have h2 := add_one_le_exp (-w)
  have e : exp (-w) * exp w = 1 := by rw [← exp_add]; simp
  have p := exp_pos w
  have m : exp w ≤ exp |w| := exp_le_exp.mpr (le_abs_self w)
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw, abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_nonpos hw, abs_of_nonpos (by have := exp_le_one_iff.mpr hw; linarith)]
    have : 1 ≤ exp (-w) := one_le_exp (by linarith)
    nlinarith

/-- `(e^x - 1)/κ → r` when `x/κ → r` and `x → 0`. -/
theorem exp_quot {ι : Type*} {f : Filter ι} {x κ : ι → ℝ} {r : ℝ} (hx : Tendsto x f (𝓝 0)) (h : Tendsto (fun i => x i / κ i) f (𝓝 r)) :
    Tendsto (fun i => (exp (x i) - 1) / κ i) f (𝓝 r) := by
  have t : Tendsto (fun i => (exp (x i) - 1) / κ i - x i / κ i) f (𝓝 0) := by
    have t1 : Tendsto (fun i => |x i| * |x i / κ i|) f (𝓝 0) := by simpa using hx.abs.mul h.abs
    refine squeeze_zero_norm' ?_ t1
    filter_upwards [hx.abs.eventually (Iic_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with i hi
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have := Real.abs_exp_sub_one_sub_id_le hi
    rwa [← sq_abs (x i), sq] at this
  simpa using t.add h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise convergence with a dominating exponential gives convergence in the weighted `L¹` norm. -/
theorem weighted {pr : Measure E} [IsProbabilityMeasure pr] (hT : ∀ C : ℝ, Integrable (fun x => exp (C * ‖x‖)) pr) (lam : ℝ) {f : ℕ → E → ℝ}
    {g : E → ℝ} (mf : ∀ K, Measurable (f K)) (mg : Measurable g) {A B : ℝ} (hb : ∀ᶠ K in atTop, ∀ x, |f K x| ≤ A * exp (B * ‖x‖))
    (ht : ∀ x, Tendsto (fun K => f K x) atTop (𝓝 (g x))) :
    Tendsto (fun K => ∫ x, |f K x - g x| * exp (lam * ‖x‖) ∂pr) atTop (𝓝 0) ∧
      ∀ᶠ K in atTop, Integrable (fun x => |f K x - g x| * exp (lam * ‖x‖)) pr := by
  have bg : ∀ x, |g x| ≤ A * exp (B * ‖x‖) := fun x =>
    le_of_tendsto (ht x).abs (hb.mono fun K h => h x)
  have iD : Integrable (fun x : E => 2 * A * exp ((B + lam) * ‖x‖)) pr := (hT _).const_mul _
  have mm : ∀ K, AEStronglyMeasurable (fun x => |f K x - g x| * exp (lam * ‖x‖)) pr := fun K =>
    ((((mf K).sub mg).abs).mul (by fun_prop)).aestronglyMeasurable
  have bd : ∀ K, (∀ x, |f K x| ≤ A * exp (B * ‖x‖)) → ∀ x, ‖|f K x - g x| * exp (lam * ‖x‖)‖ ≤ 2 * A * exp ((B + lam) * ‖x‖) := fun K h x => by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le), add_mul, exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have := (abs_sub (f K x) (g x)).trans (add_le_add (h x) (bg x))
    linarith
  refine ⟨?_, hb.mono fun K h => iD.mono' (mm K) (.of_forall (bd K h))⟩
  have := tendsto_integral_filter_of_dominated_convergence (F := fun K x => |f K x - g x| * exp (lam * ‖x‖)) (f := fun _ => (0 : ℝ))
    (μ := pr) (l := atTop) (fun x : E => 2 * A * exp ((B + lam) * ‖x‖)) (.of_forall mm) (hb.mono fun K h => .of_forall (bd K h)) iD
    (.of_forall fun x => by
      have h1 := ((ht x).sub_const (g x)).abs.mul_const (exp (lam * ‖x‖))
      simpa using h1)
  simpa using this

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The modifier `φ` of the scheme `l`. -/
noncomputable def ph (L : E → ℝ) (l : List Sub) : Phase E → ℝ := phiW (alpha l) (beta l) (Hess L) (scr L)

theorem phi_growth (h : Tame L m b M Γ γ) (l : List Sub) : ∃ A, 0 ≤ A ∧ ∀ z, |ph L l z| ≤ A * exp (2 * ‖z.1‖) := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  refine ⟨|alpha l| * M + |beta l| * ((cod E : ℝ)⁻¹ * (‖scr L 0‖ + 2 * M) ^ 2), by positivity, fun z => ?_⟩
  obtain ⟨x, u⟩ := z
  obtain ⟨b1, -⟩ := h.size x x (by simp)
  have q1 : |⟪(u : E), Hess L x u⟫| ≤ M := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_dir, one_mul]
    have := (Hess L x).le_opNorm (u : E)
    rw [norm_dir, mul_one] at this
    exact this.trans (h.hess x)
  have q2 : 0 ≤ KdkGeneral.perp (u : E) (scr L x) ∧ KdkGeneral.perp (u : E) (scr L x) ≤ ‖scr L x‖ ^ 2 := by
    rw [perp_eq]
    have := abs_real_inner_le_norm (scr L x) (u : E)
    rw [norm_dir, mul_one] at this
    have := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    exact ⟨by linarith, by linarith [sq_nonneg ⟪scr L x, (u : E)⟫]⟩
  have q3 : ‖scr L x‖ ^ 2 ≤ (‖scr L 0‖ + 2 * M) ^ 2 * exp (2 * ‖x‖) := by
    have := pow_le_pow_left₀ (norm_nonneg _) b1 2
    rw [mul_pow, ← exp_nat_mul] at this
    exact_mod_cast this
  have e1 : 1 ≤ exp (2 * ‖x‖) := one_le_exp (by positivity)
  have ci : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
  change |alpha l * ⟪(u : E), Hess L x u⟫ + beta l * ((cod E : ℝ)⁻¹ * KdkGeneral.perp (u : E) (scr L x))| ≤ _ * exp (2 * ‖x‖)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ci, abs_of_nonneg q2.1, add_mul]
  refine add_le_add ?_ ?_
  · calc |alpha l| * |⟪(u : E), Hess L x u⟫| ≤ |alpha l| * M * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left q1 (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)
  · have := q2.2.trans q3
    calc |beta l| * ((cod E : ℝ)⁻¹ * KdkGeneral.perp (u : E) (scr L x)) ≤ |beta l| * ((cod E : ℝ)⁻¹ * ((‖scr L 0‖ + 2 * M) ^ 2 * exp (2 * ‖x‖))) := by
          gcongr
      _ = _ := by ring

theorem phi_cont (h : Tame L m b M Γ γ) (l : List Sub) : Continuous (ph L l) := by
  have c1 : Continuous fun z : Phase E => (z.2 : E) := continuous_subtype_val.comp continuous_snd
  have c2 : Continuous fun z : Phase E => Hess L z.1 z.2 :=
    ((h.contGrad.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply c1
  have c3 : Continuous fun z : Phase E => scr L z.1 := h.contScr.continuous.comp continuous_fst
  unfold ph phiW KdkGeneral.perp
  fun_prop

/-- The field of the flow. -/
theorem fld_lip (h : Tame L m b M Γ γ) : LocallyLipschitz (fld (scr L)) :=
  (LipschitzWith.locallyLipschitz (lipschitzWith_smul (cod E : ℝ)⁻¹)).comp h.score.lip

/-- The end of the flow map at time `S`. -/
noncomputable def fl (L : E → ℝ) (S : ℝ) (z : Phase E) : Phase E := FlowMap.flow (fld (scr L)) S z

theorem wend_tendsto (h : Tame L m b M Γ γ) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (S0 : 0 < S) (z : Phase E) :
    Tendsto (fun K : ℕ => wend L l S K z) atTop (𝓝 (fl L S z)) := by
  have := FlowSteps.tendsto_run (fld_lip h) hd hk S0.le z
  refine this.congr fun K => ?_
  exact (run_moves (F := fld (scr L)) (l.map (scale (S / K))) K z).1

theorem step_tendsto {S : ℝ} : Tendsto (fun K : ℕ => S / K) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat S

/-- The energy error to first order. -/
theorem werr_tendsto (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1)
    {S : ℝ} (S0 : 0 < S) (z : Phase E) :
    Tendsto (fun K : ℕ => -werr L l S K z / (S / K) ^ 2) atTop (𝓝 (ph L l (fl L S z) - ph L l z)) := by
  obtain ⟨C, C0, hC⟩ := trajectory_word h.smooth hD hl hd hk
    ((isCompact_closedBall (0 : E) (‖z.1‖ + S * darc l)).prod (isCompact_univ (X := Dir E)))
  have t1 : Tendsto (fun K : ℕ => ph L l (wend L l S K z) - ph L l z) atTop (𝓝 (ph L l (fl L S z) - ph L l z)) :=
    (((phi_cont h l).tendsto _).comp (wend_tendsto h hd hk S0 z)).sub_const _
  have t2 : Tendsto (fun K : ℕ => -werr L l S K z / (S / K) ^ 2 - (ph L l (wend L l S K z) - ph L l z)) atTop (𝓝 0) := by
    have t3 : Tendsto (fun K : ℕ => C * S * (S / K) ^ 2) atTop (𝓝 0) := by
      have := (step_tendsto (S := S)).pow 2
      simpa using this.const_mul (C * S)
    refine squeeze_zero_norm' ?_ t3
    filter_upwards [eventually_ge_atTop (max 1 ⌈S⌉₊)] with K hK
    have K1 : 0 < K := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hK)
    have KS : S ≤ K := (Nat.le_ceil S).trans (by exact_mod_cast (le_max_right _ _).trans hK)
    have K0 : (0 : ℝ) < K := by exact_mod_cast K1
    have t0 : 0 < S / K := by positivity
    have hh : |S / (K : ℝ)| ≤ 1 := by rw [abs_of_pos t0, div_le_one K0]; exact KS
    have := hC (S / K) hh K z fun k hk => ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]; exact h.move l S0.le K1 z hk.le, mem_univ _⟩
    have e : -werr L l S K z / (S / K) ^ 2 - (ph L l (wend L l S K z) - ph L l z) =
        -(werr L l S K z - -(S / K) ^ 2 * (ph L l (wend L l S K z) - ph L l z)) / (S / K) ^ 2 := by
      field_simp; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (S / K : ℝ) ^ 2), div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq ?_)
    rw [abs_of_pos t0]; field_simp
  simpa using t2.add t1

theorem werr_zero (h : Tame L m b M Γ γ) {l : List Sub} (hb : StepBound L l) {S : ℝ} (S0 : 0 < S) (z : Phase E) :
    Tendsto (fun K : ℕ => werr L l S K z) atTop (𝓝 0) := by
  obtain ⟨A, B, A0, B0, hA⟩ := h.dom hb S0
  have t3 : Tendsto (fun K : ℕ => (S / K) ^ 2 * (A * exp (B * ‖z.1‖))) atTop (𝓝 0) := by
    have := (step_tendsto (S := S)).pow 2
    simpa using this.mul_const (A * exp (B * ‖z.1‖))
  refine squeeze_zero_norm' ?_ t3
  filter_upwards [eventually_ge_atTop (max 1 ⌈S⌉₊)] with K hK
  exact hA K (lt_of_lt_of_le one_pos ((le_max_left _ _).trans hK)) ((Nat.le_ceil S).trans (by exact_mod_cast (le_max_right _ _).trans hK)) z

/-! ### Means over the refreshed velocity -/

variable [Nontrivial E]

/-- The end point of the discrete trajectory. -/
noncomputable def cF (L : E → ℝ) (l : List Sub) (S : ℝ) (K : ℕ) (p : E × Dir E) : E := (wend L l S K p).1

/-- `E_u [φ(z_S) - φ(z_0)]`. -/
noncomputable def src (L : E → ℝ) (l : List Sub) (S : ℝ) (x : E) : ℝ := ∫ u, (ph L l (fl L S (x, u)) - ph L l (x, u)) ∂unif E

theorem meas_wend (h : Tame L m b M Γ γ) (l : List Sub) (S : ℝ) (K : ℕ) : Measurable (wend L l S K) ∧ Measurable (werr L l S K) := by
  have mg : Measurable fun p : E × Unit => (fun _ : Unit => fld (scr L)) p.2 p.1 := (fld_lip h).continuous.measurable.comp measurable_fst
  obtain ⟨a, b⟩ := measurable_run' (g := fun _ : Unit => fld (scr L)) mg (moves (l.map (scale (S / K))) fun _ : Fin K => ())
  have e : wend L l S K = run (fun _ : Unit => fld (scr L)) (moves (l.map (scale (S / K))) fun _ : Fin K => ()) := by
    funext z; exact (run_moves (F := fld (scr L)) (l.map (scale (S / K))) K z).1.symm
  have mL : Measurable L := h.smooth.continuous.measurable
  refine ⟨by rw [e]; exact a, ?_⟩
  exact ((mL.comp (measurable_fst.comp a)).sub (mL.comp measurable_fst)).add (b.const_mul _)

/-- A common bound for `|e^{-W} - 1|/h²` and `e^{-W}`. -/
theorem exp_bound (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hb : StepBound L l) {S : ℝ} (S0 : 0 < S) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ z : Phase E, |(exp (-werr L l S K z) - 1) / (S / K) ^ 2| ≤ A * exp (B * ‖z.1‖) ∧
      exp (-werr L l S K z) ≤ A * exp (B * ‖z.1‖) := by
  obtain ⟨A, B, A0, B0, hA⟩ := h.dom hb S0
  obtain ⟨C, C0, hC⟩ := h.crude hD l S0
  refine ⟨(A + 1) * exp C, B + C, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ⌈S⌉₊)] with K hK z
  have K1 : 0 < K := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hK)
  have KS : S ≤ K := (Nat.le_ceil S).trans (by exact_mod_cast (le_max_right _ _).trans hK)
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  have t0 : 0 < (S / K) ^ 2 := by positivity
  have w1 := hA K K1 KS z
  have w2 := hC K K1 z
  have e2 : exp |werr L l S K z| ≤ exp C * exp (C * ‖z.1‖) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have eB : 1 ≤ exp (B * ‖z.1‖) := one_le_exp (by positivity)
  have ee : exp ((B + C) * ‖z.1‖) = exp (B * ‖z.1‖) * exp (C * ‖z.1‖) := by rw [← exp_add]; congr 1; ring
  rw [ee]
  constructor
  · rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]
    have := exp_sub_one (-werr L l S K z)
    rw [abs_neg] at this
    refine this.trans ?_
    calc _ ≤ (S / K) ^ 2 * (A * exp (B * ‖z.1‖)) * (exp C * exp (C * ‖z.1‖)) := mul_le_mul w1 e2 (exp_pos _).le (by positivity)
      _ = A * exp C * (exp (B * ‖z.1‖) * exp (C * ‖z.1‖)) * (S / K) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · have : exp (-werr L l S K z) ≤ exp |werr L l S K z| := exp_le_exp.mpr (neg_le_abs _)
    calc _ ≤ 1 * exp C * (1 * exp (C * ‖z.1‖)) := by rw [one_mul, one_mul]; exact this.trans e2
      _ ≤ _ := by gcongr; linarith

theorem dens_tendsto (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hb : StepBound L l) (hl : l.reverse = l)
    (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (S0 : 0 < S) (x : E) :
    Tendsto (fun K : ℕ => (dn (unif E) (werr L l S K) x - 1) / (S / K) ^ 2) atTop (𝓝 (src L l S x)) := by
  obtain ⟨A, B, A0, B0, hA⟩ := exp_bound h hD hb S0
  have me : ∀ K : ℕ, Measurable fun u : Dir E => exp (-werr L l S K (x, u)) := fun K =>
    ((((meas_wend h l S K).2).comp measurable_prodMk_left).neg).exp
  have e : ∀ᶠ K : ℕ in atTop, ∫ u, (exp (-werr L l S K (x, u)) - 1) / (S / K) ^ 2 ∂unif E = (dn (unif E) (werr L l S K) x - 1) / (S / K) ^ 2 := by
    filter_upwards [hA] with K hK
    have i : Integrable (fun u : Dir E => exp (-werr L l S K (x, u))) (unif E) := by
      refine Integrable.of_bound (me K).aestronglyMeasurable (A * exp (B * ‖x‖)) (.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact (hK (x, u)).2
    rw [integral_div, integral_sub i (integrable_const _)]
    simp [dn]
  refine Tendsto.congr' e ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A * exp (B * ‖x‖)) (.of_forall fun K => ?_) ?_ (integrable_const _)
    (.of_forall fun u => ?_)
  · exact (((me K).sub_const 1).div_const _).aestronglyMeasurable
  · filter_upwards [hA] with K hK
    exact .of_forall fun u => (hK (x, u)).1
  · refine exp_quot ?_ (werr_tendsto h hD hl hd hk S0 (x, u))
    simpa using (werr_zero h hb S0 (x, u)).neg

theorem dens_bound (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hb : StepBound L l) {S : ℝ} (S0 : 0 < S) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ x : E, |(dn (unif E) (werr L l S K) x - 1) / (S / K) ^ 2| ≤ A * exp (B * ‖x‖) := by
  obtain ⟨A, B, A0, B0, hA⟩ := exp_bound h hD hb S0
  refine ⟨A, B, A0, B0, ?_⟩
  filter_upwards [hA] with K hK x
  have me : Measurable fun u : Dir E => exp (-werr L l S K (x, u)) := ((((meas_wend h l S K).2).comp measurable_prodMk_left).neg).exp
  have i : Integrable (fun u : Dir E => exp (-werr L l S K (x, u))) (unif E) := by
    refine Integrable.of_bound me.aestronglyMeasurable (A * exp (B * ‖x‖)) (.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact (hK (x, u)).2
  have e : ∫ u, (exp (-werr L l S K (x, u)) - 1) / (S / K) ^ 2 ∂unif E = (dn (unif E) (werr L l S K) x - 1) / (S / K) ^ 2 := by
    rw [integral_div, integral_sub i (integrable_const _)]
    simp [dn]
  rw [← e]
  have g := norm_integral_le_of_norm_le (μ := unif E) (f := fun u => (exp (-werr L l S K (x, u)) - 1) / (S / K) ^ 2)
    (integrable_const (A * exp (B * ‖x‖))) (.of_forall fun u => (hK (x, u)).1)
  rw [integral_const, probReal_univ, one_smul] at g
  exact g

theorem adj_tendsto (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hb : StepBound L l)
    (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (S0 : 0 < S) {a : E → ℝ} (ca : Continuous a) {A' B' : ℝ} (B0' : 0 ≤ B')
    (ha : ∀ x, |a x| ≤ A' * exp (B' * ‖x‖)) (x : E) :
    Tendsto (fun K : ℕ => adj (unif E) (cF L l S K) (werr L l S K) a x) atTop (𝓝 (∫ u, a (fl L S (x, u)).1 ∂unif E)) := by
  obtain ⟨A, B, A0, B0, hA⟩ := exp_bound h hD hb S0
  have A0' : 0 ≤ A' := by
    have := (abs_nonneg _).trans (ha 0); simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A' * exp (B' * (‖x‖ + S * darc l)) * (A * exp (B * ‖x‖)))
    (.of_forall fun K => ?_) ?_ (integrable_const _) (.of_forall fun u => ?_)
  · obtain ⟨m1, m2⟩ := meas_wend h l S K
    have m3 : Measurable fun u : Dir E => a (cF L l S K (x, u)) := ca.measurable.comp ((measurable_fst.comp m1).comp measurable_prodMk_left)
    exact (m3.mul ((m2.comp measurable_prodMk_left).neg).exp).aestronglyMeasurable
  · filter_upwards [hA, eventually_ge_atTop 1] with K hK K1
    refine .of_forall fun u => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul ((ha _).trans ?_) (hK (x, u)).2 (exp_pos _).le (by positivity)
    have := h.move l S0.le K1 (x, u) le_rfl
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ B0')) A0'
    exact this
  · have t1 : Tendsto (fun K : ℕ => a (cF L l S K (x, u))) atTop (𝓝 (a (fl L S (x, u)).1)) :=
      (ca.tendsto _).comp ((continuous_fst.tendsto _).comp (wend_tendsto h hd hk S0 (x, u)))
    have t2 : Tendsto (fun K : ℕ => exp (-werr L l S K (x, u))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp (werr_zero h hb S0 (x, u)).neg
      rw [neg_zero, exp_zero] at this
      exact this
    simpa using t1.mul t2

theorem adj_bound (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hb : StepBound L l) {S : ℝ} (S0 : 0 < S)
    {a : E → ℝ} {A' B' : ℝ} (B0' : 0 ≤ B') (ha : ∀ x, |a x| ≤ A' * exp (B' * ‖x‖)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ x : E, |adj (unif E) (cF L l S K) (werr L l S K) a x| ≤ A * exp (B * ‖x‖) := by
  obtain ⟨A, B, A0, B0, hA⟩ := exp_bound h hD hb S0
  have A0' : 0 ≤ A' := by
    have := (abs_nonneg _).trans (ha 0); simpa using this
  have d0 := darc_nonneg l
  refine ⟨A' * exp (B' * (S * darc l)) * A, B' + B, by positivity, by positivity, ?_⟩
  filter_upwards [hA, eventually_ge_atTop 1] with K hK K1 x
  have e : A' * exp (B' * (S * darc l)) * A * exp ((B' + B) * ‖x‖) = A' * exp (B' * (‖x‖ + S * darc l)) * (A * exp (B * ‖x‖)) := by
    have e1 : exp ((B' + B) * ‖x‖) = exp (B' * ‖x‖) * exp (B * ‖x‖) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (B' * (‖x‖ + S * darc l)) = exp (B' * ‖x‖) * exp (B' * (S * darc l)) := by rw [← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  rw [e]
  have g := norm_integral_le_of_norm_le (μ := unif E) (f := fun u => a (cF L l S K (x, u)) * exp (-werr L l S K (x, u)))
    (integrable_const (A' * exp (B' * (‖x‖ + S * darc l)) * (A * exp (B * ‖x‖)))) (.of_forall fun u => ?_)
  · rw [integral_const, probReal_univ, one_smul] at g
    exact g
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  refine mul_le_mul ((ha _).trans ?_) (hK (x, u)).2 (exp_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.move l S0.le K1 (x, u) le_rfl) B0')) A0'

end RTS.BiasSource
