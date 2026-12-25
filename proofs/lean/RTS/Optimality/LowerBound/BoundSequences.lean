import RTS.Optimality.LowerBound.BoundStatement
import RTS.Optimality.LowerBound.BestPointsOnLine

/-!
# The information bound for sequences of methods (paper: `thm:info`)

The method with the number `n` uses about `n` data, and `n` tends to infinity. These are the statements of the main text. They follow from the
bounds for a fixed method in `InfoTypical`, in which one large `n₀` works for all methods.

* `Follow`: the points follow the target `π`. In the run at the target `π` the sum `∑ b_k g(x_k) / n` exceeds `E_π g + κ` with a probability that
  tends to zero, for every `κ > 0` and every continuous function `g ≥ 0` with compact support.
* `worst`: `n` times the largest mean squared error over the targets `π_ε ∝ exp (-L - ε ψ)` with `|ε| ≤ c / √n`.
* `samplers`: if the points follow the target, the lower limit of `worst` is at least the value `V A L f`, in the supremum over `ψ` and `c`.
* `follow_target`: the same for a target of class (b) and errors with covariance `σ₁² I`, with the number `𝒱(f)`. This is part (ii) of the theorem.
* `all_methods`: part (iii), for all methods that use at most `n` data, up to an event whose probability tends to zero.
* `design_follow`, `attained`, `sharp`: independent points with the law `π` follow the target, and the supremum is then equal to `σ₁² 𝒱(f)`.
* `better`: independent points with a density proportional to `|∇w|` with respect to `π` have the smaller value `σ₁² (E_π |∇w|)²`.
* `line`: on the line no methods with at most `n` data have a smaller value than that.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoLimit

open InfoOracle InfoTilt InfoDirection InfoValue InfoMain InfoDesign CostSequential

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L ψ f w : E → ℝ} {A : E → E →L[ℝ] E} {s : E → E} {a σ₁ : ℝ}

/-- The noisy scores of the target `π ∝ exp (-L)` itself. -/
noncomputable def base (cL : ContDiff ℝ 1 L) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) : Family E :=
  oracle cL (ψ := fun _ => 0) contDiff_const cA iA

/-- The run at the target `π` does not depend on `ψ`. -/
theorem used_base (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (M : Method.{u, v} E) (g : E → ℝ)
    (ω : M.W × (ℕ → E)) : M.used (oracle cL cψ cA iA) g 0 ω = M.used (base cL cA iA) g 0 ω := by
  have h : (oracle cL cψ cA iA).ans 0 = (base cL cA iA).ans 0 := by
    funext q z
    simp only [Family.ans, zero_smul, sub_zero]
    rfl
  have k : ∀ n, M.hist (oracle cL cψ cA iA) 0 n ω = M.hist (base cL cA iA) 0 n ω := fun n => by
    rw [Method.hist, Method.hist, h]
  simp only [Method.used, Method.ask, k]

/-- **The points of a sequence of methods follow the target** `π`. For every continuous `g ≥ 0` with compact support and every `κ > 0` the
probability of `∑ b_k g(x_k) > n (E_π g + κ)` in the run of the method with the number `n` at the target `π` tends to zero. -/
def Follow (cL : ContDiff ℝ 1 L) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (M : ℕ → Method.{u, v} E) : Prop :=
  ∀ g : E → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) → ∀ κ > 0, Tendsto (fun n : ℕ =>
    (M n).P {ω | ENNReal.ofReal (n * ((∫ x, g x ∂volume.tilted fun x => -L x) + κ)) < (M n).used (base cL cA iA) g 0 ω}) atTop (𝓝 0)

/-- `n` times the largest mean squared error over the targets `π_ε ∝ exp (-L - ε ψ)` with `|ε| ≤ c / √n`. -/
noncomputable def worst (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (f : E → ℝ) (c : ℝ) (n : ℕ)
    (M : Method.{u, v} E) : ℝ≥0∞ :=
  n * ⨆ (ε : ℝ) (_ : |ε| ≤ c / √(n : ℝ)), M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x))

theorem cast_mul {n : ℕ} (hn : 0 < n) (r : ℝ) : (n : ℝ≥0∞) * ENNReal.ofReal (r / n) = ENNReal.ofReal r := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul np.le, mul_div_cancel₀ _ np.ne']

theorem le_worst (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) {c : ℝ} {n : ℕ} (hn : 0 < n)
    {M : Method.{u, v} E} {r ε : ℝ} (e1 : |ε| ≤ c / √(n : ℝ))
    (e2 : ENNReal.ofReal (r / n) ≤ M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x))) :
    ENNReal.ofReal r ≤ worst cL cψ cA iA f c n M := by
  rw [← cast_mul hn r]
  exact mul_le_mul' le_rfl (e2.trans (le_iSup₂ (f := fun (ε : ℝ) (_ : |ε| ≤ c / √(n : ℝ)) =>
    M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x))) ε e1))

/-- **The information bound for methods whose points follow the target**, for every target with a continuously differentiable potential and for
errors whose covariance `A(x) A(x)ᵀ` depends on the position. -/
theorem samplers (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (hf : Integrable f (volume.tilted fun x => -L x))
    (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) {M : ℕ → Method.{u, v} E} (hM : Follow cL cA iA M) :
    V A L f ≤ ⨆ (ψ : E → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ) (c : ℝ) (_ : 0 < c),
      liminf (fun n : ℕ => worst cL (h.1.of_le (by simp)) cA iA f c n (M n)) atTop := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  have y1 : y ≠ ∞ := (hy.trans_le le_top).ne
  have z1 : z ≠ ∞ := (hzy.trans_le le_top).ne
  have zy : z.toReal < y.toReal := (ENNReal.toReal_lt_toReal z1 y1).mpr hzy
  have z0 : 0 ≤ z.toReal := ENNReal.toReal_nonneg
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (y.toReal - z.toReal) / (z.toReal + 1) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) (by linarith)
  have low : z.toReal ≤ y.toReal / (1 + κ) := by
    rw [le_div_iff₀ (by linarith)]
    have : κ * (z.toReal + 1) = y.toReal - z.toReal := by rw [hκ]; exact div_mul_cancel₀ _ (by linarith)
    nlinarith
  obtain ⟨ψ, cψ, sψ, J0, c1, c, c0, p, p0, n₀, n0, h⟩ := information_bound_typical.{u, v} cL iL hf cA iA (v := y.toReal)
    (by rwa [ENNReal.ofReal_toReal y1]) κ0.le
  refine lt_of_lt_of_le hxz (le_trans ?_ (le_iSup₂_of_le ψ ⟨cψ, sψ⟩ (le_iSup₂_of_le c c0 le_rfl)))
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ x, info A ψ x ∂volume.tilted fun x => -L x := ⟨_, rfl⟩
  rw [← hJ] at J0
  simp only [← hJ] at h
  have cj : Continuous (info A ψ) := ((continuous_inverse cA iA).clm_apply (continuous_gradient c1)).norm.pow 2
  have sj : HasCompactSupport (info A ψ) := sψ.mono' fun x hx => support_fderiv_subset ℝ fun z => hx (by
    rw [info, gradient, show fderiv ℝ ψ x = 0 from z]; simp)
  have t := hM (info A ψ) cj sj (fun x => sq_nonneg _) (κ * J) (mul_pos κ0 J0)
  rw [← hJ] at t
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [t.eventually_le_const (ENNReal.ofReal_pos.mpr p0), eventually_ge_atTop (⌈n₀⌉₊ + 1)] with n h1 h2
  have n2 : n₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈n₀⌉₊ ≤ n))
  have cond : (M n).P {ω | ENNReal.ofReal ((1 + κ) * (n * J)) < (M n).used (oracle cL c1 cA iA) (info A ψ) 0 ω} ≤ ENNReal.ofReal p := by
    simp only [used_base]
    rw [show (1 + κ) * (n * J) = n * (J + κ * J) by ring]
    exact h1
  obtain ⟨ε, e1, e2⟩ := h n n2 κ κ0.le le_rfl (M n) cond
  calc z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal z1).symm
    _ ≤ ENNReal.ofReal (y.toReal / (1 + κ)) := ENNReal.ofReal_le_ofReal low
    _ ≤ _ := le_worst cL c1 cA iA (by omega) e1 (by rw [div_div]; exact e2)

/-- **The information bound for averages** (`thm:info`(ii)). The target belongs to class (b), `f(x)` is in `𝒮`, and the scores of single data have
Gaussian errors with covariance `σ₁² I`. For every sequence of methods whose points follow the target, `n` times the largest mean squared error
over the targets at a distance of order `n^(-1/2)` has a lower limit of at least `σ₁² 𝒱(f)`, in the supremum over the directions `ψ`. -/
theorem follow_target (T : Target L s) (hf : Pos f) (σ0 : 0 < σ₁) {M : ℕ → Method.{u, v} E}
    (hM : Follow (T.smooth.of_le (by simp)) continuous_const (fun _ => isUnit_iso (E := E) σ0) M) :
    ENNReal.ofReal (σ₁ ^ 2 * DuoValue.value L f) ≤ ⨆ (ψ : E → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ) (c : ℝ) (_ : 0 < c),
      liminf (fun n : ℕ => worst (T.smooth.of_le (by simp)) (h.1.of_le (by simp)) continuous_const (fun _ => isUnit_iso σ0) f c n (M n)) atTop := by
  have := T.prob
  rw [← T.V_value hf σ0]
  exact samplers _ T.integrable ((T.mem hf).integrable one_le_two) _ _ hM

/-- **The bound for all methods** (`thm:info`(iii)). Let `ψ` have compact support and `|∇ψ| ≤ 1`. For every sequence of methods for which the
probability of using more than `n` data at the target `π` tends to zero, the same lower limit is at least `σ₁² Cov_π (f, ψ)²`. -/
theorem all_methods (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (cψ : ContDiff ℝ 1 ψ) (sψ : HasCompactSupport ψ)
    (hψ : ∀ x, ‖gradient ψ x‖ ≤ 1) (hf : Integrable f (volume.tilted fun x => -L x)) (σ0 : 0 < σ₁) {M : ℕ → Method.{u, v} E}
    (hM : Tendsto (fun n : ℕ => (M n).P {ω | (n : ℝ≥0∞) <
      (M n).used (base cL continuous_const fun _ => isUnit_iso (E := E) σ0) (fun _ => 1) 0 ω}) atTop (𝓝 0)) :
    ENNReal.ofReal (σ₁ ^ 2 * cov[f, ψ; volume.tilted fun x => -L x] ^ 2) ≤ ⨆ (c : ℝ) (_ : 0 < c),
      liminf (fun n : ℕ => worst cL cψ continuous_const (fun _ => isUnit_iso σ0) f c n (M n)) atTop := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  have y1 : y ≠ ∞ := (hy.trans ENNReal.ofReal_lt_top).ne
  have y2 : y.toReal < σ₁ ^ 2 * cov[f, ψ; volume.tilted fun x => -L x] ^ 2 := (ENNReal.lt_ofReal_iff_toReal_lt y1).mp hy
  obtain ⟨c, c0, p, p0, n₀, n0, h⟩ := information_bound_free_typical.{u, v} cL iL cψ sψ hψ hf σ0 (v := y.toReal / σ₁ ^ 2)
    (by rw [div_lt_iff₀' (by positivity)]; exact y2)
  refine lt_of_lt_of_le hxy (le_trans ?_ (le_iSup₂_of_le c c0 le_rfl))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hM.eventually_le_const (ENNReal.ofReal_pos.mpr p0), eventually_ge_atTop (⌈n₀⌉₊ + 1)] with n h1 h2
  have n2 : n₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈n₀⌉₊ ≤ n))
  obtain ⟨ε, e1, e2⟩ := h n n2 (M n) (by
    simp only [scores, used_base, ENNReal.ofReal_natCast]
    exact h1)
  rw [mul_div_cancel₀ _ (by positivity : σ₁ ^ 2 ≠ 0)] at e2
  exact (ENNReal.ofReal_toReal y1).symm.le.trans (le_worst cL cψ continuous_const (fun _ => isUnit_iso σ0) (by omega) e1 e2)

/-! ### Independent points -/

/-- **Independent points with the law `π` follow the target.** -/
theorem design_follow (cL : ContDiff ℝ 1 L) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) [IsProbabilityMeasure (volume.tilted fun x => -L x)]
    {F : E → E} (mF : Measurable F) (a : ℝ) : Follow cL cA iA fun n => design (volume.tilted fun x => -L x) (base cL cA iA) mF a n := by
  intro g cg sg g0 κ κ0
  have mg := cg.measurable
  obtain ⟨K, hK⟩ := sg.exists_bound_of_continuous cg
  have g2 : MemLp g 2 (volume.tilted fun x => -L x) := MemLp.of_bound mg.aestronglyMeasurable K (.of_forall hK)
  obtain ⟨G, hG⟩ : ∃ G, G = ∫ x, g x ∂volume.tilted fun x => -L x := ⟨_, rfl⟩
  have G0 : 0 ≤ G := hG ▸ integral_nonneg g0
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ x, (g x - G) ^ 2 ∂volume.tilted fun x => -L x := ⟨_, rfl⟩
  rw [← hG]
  have G1 : 0 < G + κ / 2 := by positivity
  have b : ∀ n : ℕ, 0 < n → (design (volume.tilted fun x => -L x) (base cL cA iA) mF a n).P {ω | ENNReal.ofReal (n * (G + κ)) <
      (design (volume.tilted fun x => -L x) (base cL cA iA) mF a n).used (base cL cA iA) g 0 ω} ≤
        ENNReal.ofReal (W / n / (κ / 2) ^ 2) := fun n hn => by
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have q : ∀ ω : (ℕ → E) × (ℕ → E), ((design (volume.tilted fun x => -L x) (base cL cA iA) mF a n).used (base cL cA iA) g 0 ω /
        ENNReal.ofReal n - ENNReal.ofReal (G + κ / 2)) ^ 2 ≤ ENNReal.ofReal (((∑ k ∈ range n, g (ω.1 k)) / n - G) ^ 2) := fun ω => by
      rw [InfoSharp.design_used mF a n g0, ← ENNReal.ofReal_div_of_pos np, ← ENNReal.ofReal_sub _ G1.le]
      rcases le_total 0 ((∑ k ∈ range n, g (ω.1 k)) / n - G) with h | h
      · rw [ENNReal.ofReal_pow h]
        exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (by linarith)) 2
      · rw [ENNReal.ofReal_of_nonpos (by linarith)]; simp
    have k : ∫⁻ ω : (ℕ → E) × (ℕ → E), ((design (volume.tilted fun x => -L x) (base cL cA iA) mF a n).used (base cL cA iA) g 0 ω /
        ENNReal.ofReal n - ENNReal.ofReal (G + κ / 2)) ^ 2 ∂(draws (volume.tilted fun x => -L x)).prod (draws (stdGaussian E)) ≤
          ENNReal.ofReal (W / n / (κ / 2) ^ 2 * (κ / 2 / (G + κ / 2) * (G + κ / 2)) ^ 2) := by
      refine (lintegral_mono q).trans (le_of_eq ?_)
      rw [hG, InfoSharp.average_var mg g2 np, ← hG, ← hW, div_mul_cancel₀ _ G1.ne', div_mul_cancel₀ _ (by positivity)]
    have r := (design (volume.tilted fun x => -L x) (base cL cA iA) mF a n).used_markov (base cL cA iA) mg np G1 (by positivity) k
    rwa [show (1 + κ / 2 / (G + κ / 2)) * (n * (G + κ / 2)) = n * (G + κ) by field_simp; ring] at r
  have l : Tendsto (fun n : ℕ => ENNReal.ofReal (W / n / (κ / 2) ^ 2)) atTop (𝓝 0) := by
    have l1 : Tendsto (fun n : ℕ => W / n / (κ / 2) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat W).div_const ((κ / 2) ^ 2)
    have l2 := (ENNReal.continuous_ofReal.tendsto 0).comp l1
    rw [ENNReal.ofReal_zero] at l2
    exact l2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l (.of_forall fun _ => zero_le) ((eventually_gt_atTop 0).mono b)

/-- An upper bound for the upper limit of the largest error. -/
theorem limsup_worst (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) {c r : ℝ} (r0 : 0 ≤ r)
    {M : ℕ → Method.{u, v} E} (h : ∀ η > 0, ∃ N₀ > 0, ∀ n : ℕ, N₀ ≤ n → ∀ ε : ℝ, |ε| ≤ c / √(n : ℝ) →
      (M n).mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ≤ ENNReal.ofReal ((r + η) / n)) :
    limsup (fun n : ℕ => worst cL cψ cA iA f c n (M n)) atTop ≤ ENNReal.ofReal r := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨N₀, n0, h⟩ := h η (NNReal.coe_pos.mpr hη)
  refine limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop N₀).mono fun n hn => ?_)
  rw [← ENNReal.ofReal_coe_nnreal (p := η), ← ENNReal.ofReal_add r0 η.coe_nonneg, ← cast_mul (by omega : 0 < n)]
  exact mul_le_mul' le_rfl (iSup₂_le fun ε hε => h n hn ε hε)

/-- **The bound is attained.** Let `w` solve `Δw + s · ∇w = f - a`. The methods with `n` independent points of law `π` and one datum at each point have
the upper limit `σ₁² 𝒱(f)` for every direction `ψ` and every `c > 0`. -/
theorem attained (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁) (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (sψ : HasCompactSupport ψ) {c : ℝ} (hc : 0 < c) [IsProbabilityMeasure (volume.tilted fun x => -L x)] (mw : Measurable (gradient w)) :
    limsup (fun n : ℕ => worst (T.smooth.of_le (by simp)) (cψ.of_le (by simp)) continuous_const (fun _ => isUnit_iso σ0) f c n
      (design (volume.tilted fun x => -L x) (base (T.smooth.of_le (by simp)) continuous_const fun _ => isUnit_iso (E := E) σ0) mw a n)) atTop ≤
        ENNReal.ofReal (σ₁ ^ 2 * DuoValue.value L f) := by
  rw [T.value_solution hw e]
  have I0 : 0 ≤ ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x := integral_nonneg fun _ => sq_nonneg _
  exact limsup_worst _ _ _ _ (by positivity) fun η hη => InfoSharp.design_limit T hw e σ0 mw (T.mem_gradient hw) cψ sψ (cψ.of_le (by simp))
    (integral_congr_ae (.of_forall fun x => real_inner_comm _ _)) hc hη

/-- **The value of the bound is exact, and its hypothesis can hold.** The methods with independent points of law `π` follow the target, and the
supremum in `follow_target` is equal to `σ₁² 𝒱(f)`. -/
theorem sharp (T : Target L s) (hf : Pos f) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁) :
    ∃ M : ℕ → Method.{u, u} E, Follow (T.smooth.of_le (by simp)) continuous_const (fun _ => isUnit_iso (E := E) σ0) M ∧
      (⨆ (ψ : E → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ) (c : ℝ) (_ : 0 < c), liminf (fun n : ℕ =>
        worst (T.smooth.of_le (by simp)) (h.1.of_le (by simp)) continuous_const (fun _ => isUnit_iso σ0) f c n (M n)) atTop) =
          ENNReal.ofReal (σ₁ ^ 2 * DuoValue.value L f) := by
  have := T.prob
  have mw : Measurable (gradient w) := (continuous_gradient (hw.smooth.of_le (by simp))).measurable
  have hM := design_follow (T.smooth.of_le (by simp)) continuous_const (fun _ => isUnit_iso (E := E) σ0) mw a
  refine ⟨_, hM, le_antisymm (iSup₂_le fun ψ h => iSup₂_le fun c hc => ?_) (follow_target T hf σ0 hM)⟩
  exact le_trans liminf_le_limsup (attained T hw e σ0 h.1 h.2 hc mw)

/-- **Points that are chosen for `f` can do better.** Let `E_π |∇w| > 0`. There are methods that ask for one datum at each of `n` independent points,
whose density with respect to `π` is proportional to `|∇w|`, such that the upper limit is at most `σ₁² (E_π |∇w|)²` for every direction `ψ` and
every `c > 0`. The method with the number `n` uses `n` data. -/
theorem better (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁)
    (D0 : 0 < ∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) :
    ∃ ν : Measure E, ν = ((volume.tilted fun x => -L x).withDensity fun x =>
      ENNReal.ofReal (‖gradient w x‖ / ∫ y, ‖gradient w y‖ ∂volume.tilted fun x => -L x)) ∧
      ∃ _ : IsProbabilityMeasure ν, ∃ F : E → E, ∃ mF : Measurable F, ∃ M : ℕ → Method.{u, u} E,
      (∀ n, M n = design ν (base (T.smooth.of_le (by simp)) continuous_const fun _ => isUnit_iso (E := E) σ0) mF a n) ∧
      (∀ n ω, (M n).used (base (T.smooth.of_le (by simp)) continuous_const fun _ => isUnit_iso (E := E) σ0) (fun _ => 1) 0 ω = n) ∧
      ∀ (ψ : E → ℝ) (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ), HasCompactSupport ψ → ∀ c > 0,
        limsup (fun n : ℕ => worst (T.smooth.of_le (by simp)) (cψ.of_le (by simp)) continuous_const (fun _ => isUnit_iso σ0) f c n (M n)) atTop ≤
          ENNReal.ofReal (σ₁ ^ 2 * (∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) ^ 2) := by
  obtain ⟨ν, hν, pν, F, mF, h⟩ := InfoSharp.better T hw e σ0 D0
  refine ⟨ν, hν, pν, F, mF, _, fun n => rfl, fun n ω => ?_, fun ψ cψ sψ c hc => ?_⟩
  · refine (InfoSharp.design_used mF a n (fun _ => zero_le_one) 0 ω).trans ?_
    simp
  · exact limsup_worst _ _ _ _ (by positivity) fun η hη => h ψ cψ sψ (cψ.of_le (by simp)) c hc η hη

/-- **The best points on the line.** For every sequence of methods on the line for which the probability of using more than `n` data at the target
tends to zero, the lower limit is at least `σ₁² (E_π |w'|)²`, in the supremum over the directions `ψ`. The methods in `better` attain it. -/
theorem line {L f w s : ℝ → ℝ} (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁)
    {M : ℕ → Method.{0, v} ℝ} (hM : Tendsto (fun n : ℕ => (M n).P {ω | (n : ℝ≥0∞) <
      (M n).used (base (T.smooth.of_le (by simp)) continuous_const fun _ => isUnit_iso (E := ℝ) σ0) (fun _ => 1) 0 ω}) atTop (𝓝 0)) :
    ENNReal.ofReal (σ₁ ^ 2 * (∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) ^ 2) ≤
      ⨆ (ψ : ℝ → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ) (c : ℝ) (_ : 0 < c), liminf (fun n : ℕ =>
        worst (T.smooth.of_le (by simp)) (h.1.of_le (by simp)) continuous_const (fun _ => isUnit_iso σ0) f c n (M n)) atTop := by
  have := T.prob
  refine le_of_forall_lt fun x hx => ?_
  have x1 : x ≠ ∞ := (hx.trans ENNReal.ofReal_lt_top).ne
  have x2 := (ENNReal.lt_ofReal_iff_toReal_lt x1).mp hx
  rw [← div_lt_iff₀' (by positivity)] at x2
  obtain ⟨ψ, cψ, sψ, lψ, h⟩ := InfoFree.line_cov T hw e x2
  rw [div_lt_iff₀' (by positivity)] at h
  exact ((ENNReal.lt_ofReal_iff_toReal_lt x1).mpr h).trans_le ((all_methods (T.smooth.of_le (by simp)) T.integrable (cψ.of_le (by simp)) sψ lψ
    ((T.data hw e).1.integrable one_le_two) σ0 hM).trans (le_iSup₂_of_le ψ ⟨cψ, sψ⟩ le_rfl))

end RTS.InfoLimit
