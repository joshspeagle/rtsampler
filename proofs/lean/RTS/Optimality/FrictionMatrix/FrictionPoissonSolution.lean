import RTS.Optimality.FrictionMatrix.FrictionPoissonSize
import RTS.Optimality.FrictionMatrix.FrictionPoissonOneStep
import RTS.Optimality.FrictionMatrix.FrictionPoissonUnique

/-!
# The Poisson equation for a friction matrix, part 7: the solution (paper: `thm:friction-matrix`)

`solv`: under the conditions `FricDefs.Data`, and with the three statements `Energy`, `Merge` and `Keep`, the equation
`genM s (fr Q) φ = g - ∫ g` has a smooth solution of slow growth for every smooth `g` of slow growth.

The solution is a limit of the normalized discounted sums `ps n` of `FripSum` as the step `1 / n` tends to zero, along an ultrafilter.
* `limit`: if `c n (Mn + 1)` is bounded, then `c n ps n` converges with all derivatives to a function `φ` of the class, and
  `genM s (fr Q) φ = a - (lim c n) g` for a number `a`. This uses the bounds of `FripSize` and Taylor's formula in `FripTaylor`.
* `bounded`: the size `Mn` of `ps n` stays bounded. Otherwise `c n = 1 / (Mn + 1)` tends to zero, and the limit is constant by the uniqueness
  in `FripLiouville`, hence zero. But the size is almost attained at states `z n` that stay in a ball, so the limit is not zero.
* `solv` is `limit` for `c n = 1`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripSolve

open DerivNorm StepExpansion FricDefs FripOp FripUnif FripSum FripSize FripTaylor FripLiouville DuoMatrix
open MdlDecLim (ultra_limit number dn_tends hyp hyp_le)
open Schedules (Gr)

section smooth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The limit of `MdlDecLim.ultra_limit` when only almost all of the functions are smooth. -/
theorem ultra_limit' [FiniteDimensional ℝ Z] (U : Ultrafilter ℕ) {f : ℕ → Z → ℝ} (hf : ∀ᶠ n in (U : Filter ℕ), ContDiff ℝ ∞ (f n))
    (hb : ∀ (k : ℕ) (r : ℝ), ∃ B, ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ Metric.ball (0 : Z) r, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B) :
    ∃ g : Z → ℝ, ContDiff ℝ ∞ g ∧ ∀ (k : ℕ) (x : Z),
      Tendsto (fun n => iteratedFDeriv ℝ k (f n) x) U (𝓝 (iteratedFDeriv ℝ k g x)) := by
  classical
  let f' : ℕ → Z → ℝ := fun n => if ContDiff ℝ ∞ (f n) then f n else fun _ => 0
  have e : ∀ᶠ n in (U : Filter ℕ), f' n = f n := hf.mono fun n hn => if_pos hn
  have s' : ∀ n, ContDiff ℝ ∞ (f' n) := fun n => by
    by_cases h : ContDiff ℝ ∞ (f n)
    · simp only [f', if_pos h]; exact h
    · simp only [f', if_neg h]; exact contDiff_const
  obtain ⟨g, cg, tg⟩ := ultra_limit U s' fun k r => by
    obtain ⟨B, hB⟩ := hb k r
    exact ⟨B, by filter_upwards [hB, e] with n h1 h2; rw [h2]; exact h1⟩
  exact ⟨g, cg, fun k x => (tg k x).congr' (e.mono fun n hn => by rw [hn])⟩

/-- Convergence along points that converge. -/
theorem moving {l : Filter ℕ} {f : ℕ → Z → ℝ} (hf : ∀ᶠ n in l, ContDiff ℝ ∞ (f n))
    (hb : ∀ r : ℝ, ∃ B, ∀ᶠ n in l, ∀ x ∈ Metric.ball (0 : Z) r, ‖iteratedFDeriv ℝ 1 (f n) x‖ ≤ B) {x : ℕ → Z} {x₀ : Z} {y : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (h : Tendsto (fun n => f n x₀) l (𝓝 y)) : Tendsto (fun n => f n (x n)) l (𝓝 y) := by
  obtain ⟨B, hB⟩ := hb (‖x₀‖ + 1)
  have m0 : x₀ ∈ Metric.ball (0 : Z) (‖x₀‖ + 1) := by simp
  have near : ∀ᶠ n in l, x n ∈ Metric.ball (0 : Z) (‖x₀‖ + 1) := hx.eventually (Metric.isOpen_ball.mem_nhds m0)
  have t : Tendsto (fun n => B * ‖x n - x₀‖) l (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul B)
    rwa [mul_zero] at this
  have d : Tendsto (fun n => f n (x n) - f n x₀) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t
    filter_upwards [hf, hB, near] with n h1 h2 h3
    refine (convex_ball (0 : Z) (‖x₀‖ + 1)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => (h1.differentiable (by simp)).differentiableAt) (fun w hw => ?_) m0 h3
    rw [ChainGenerator.norm_fderiv1]; exact h2 w hw
  have := d.add h
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-- A bounded sequence times a null sequence. -/
theorem null {l : Filter ℕ} {a b : ℕ → ℝ} {B : ℝ} (ha : ∀ᶠ n in l, |a n| ≤ B) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun n => b n * a n) l (𝓝 0) := by
  have t : Tendsto (fun n => |b n| * B) l (𝓝 0) := by simpa using hb.abs.mul_const B
  refine squeeze_zero_norm' ?_ t
  filter_upwards [ha] with n hn
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

end smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ : ℝ} {V : E × E → ℝ} {κ K c₀ θ₀ h₀ : ℝ}
  {g : E × E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tst {φ : E × E → ℝ} (h : SC V φ) : Test V {0} φ :=
  ⟨h, fun g hg z => by
    have e : g = 0 := hg
    rw [e, Prod.mk_zero_zero, add_zero]⟩

set_option maxHeartbeats 800000 in
/-- **The limit of scaled discounted sums.** -/
theorem limit (cs : Continuous s) (cQ : Continuous Q) (H : Energy s Q V κ K c₀ θ₀ h₀) (hM : Merge s Q V) (hK : Keep s Q V)
    (hg : SC V g) {c : ℕ → ℝ} (c0 : ∀ n, 0 ≤ c n) {B : ℝ}
    (hc : ∀ᶠ n in (hyp : Filter ℕ), c n * (Mn V θ₀ (ps s Q g n) + 1) ≤ B) : ∃ (φ : E × E → ℝ) (a r : ℝ), SC V φ ∧
      Tendsto c hyp (𝓝 r) ∧ (∀ z, genM s (fr Q) φ z = a - r * g z) ∧ ∀ (x : ℕ → E × E) (x₀ : E × E), Tendsto x hyp (𝓝 x₀) →
        Tendsto (fun n => c n * ps s Q g n (x n)) hyp (𝓝 (φ x₀)) := by
  have ge : ∀ N : ℕ, ∀ᶠ n in (hyp : Filter ℕ), n ≥ N := fun N => hyp_le (eventually_ge_atTop N)
  have Mp : ∀ n, 0 ≤ Mn V θ₀ (ps s Q g n) := fun n => Mn_nonneg _ _ _
  have B0 : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hc.exists
    exact (mul_nonneg (c0 n) (by linarith [Mp n])).trans hn
  obtain ⟨f, hf⟩ : ∃ f : ℕ → E × E → ℝ, f = fun n z => c n • ps s Q g n z := ⟨_, rfl⟩
  -- bounds for all derivatives and all exponents
  have bd : ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ C, 0 ≤ C ∧ ∀ᶠ n in (hyp : Filter ℕ), SC V (f n) ∧ ∀ z, dn k (f n) z ≤ C * exp (θ * V z) := by
    intro k θ θ0
    obtain ⟨C, C0, n₁, -, h₁⟩ := der H cs cQ hM hK hg k θ0
    refine ⟨C * B, by positivity, ?_⟩
    filter_upwards [ge n₁, hc] with n hn hb
    obtain ⟨sc, b⟩ := h₁ n hn
    rw [hf]
    refine ⟨sc.smul (c n), fun z => ?_⟩
    change dn k (fun z => c n • ps s Q g n z) z ≤ _
    rw [dn_smul sc.1, abs_of_nonneg (c0 n)]
    calc _ ≤ c n * (C * (Mn V θ₀ (ps s Q g n) + 1) * exp (θ * V z)) := mul_le_mul_of_nonneg_left (b z) (c0 n)
      _ = C * (c n * (Mn V θ₀ (ps s Q g n) + 1)) * exp (θ * V z) := by ring
      _ ≤ _ := by gcongr
  have sm : ∀ᶠ n in (hyp : Filter ℕ), ContDiff ℝ ∞ (f n) := by
    obtain ⟨C, -, h⟩ := bd 0 1 one_pos
    exact h.mono fun n hn => hn.1.1
  have lc : ∀ (k : ℕ) (r : ℝ), ∃ B', ∀ᶠ n in (hyp : Filter ℕ), ∀ x ∈ Metric.ball (0 : E × E) r, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B' := by
    intro k r
    obtain ⟨C, C0, h⟩ := bd k 1 one_pos
    refine ⟨C * exp (1 * (c₀ * (1 + r ^ 2))), h.mono fun n hn x hx => (le_dn le_rfl _ x).trans ((hn.2 x).trans ?_)⟩
    have := H.high x
    have := (mem_ball_zero_iff.mp hx).le
    have := H.c0
    gcongr
    refine (H.high x).trans ?_
    gcongr
  obtain ⟨φ, cφ, tφ⟩ := ultra_limit' hyp sm lc
  have pt : ∀ z, Tendsto (fun n => f n z) hyp (𝓝 (φ z)) := fun z => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E × E) ℝ 0).continuous.tendsto _).comp (tφ 0 z)
    simpa [Function.comp_def] using this
  have scφ : SC V φ := ⟨cφ, fun k θ θ0 => by
    obtain ⟨C, C0, h⟩ := bd k θ θ0
    refine ⟨C, C0, fun z => ?_⟩
    rw [abs_of_nonneg (dn_nonneg _ _ _)]
    exact le_of_tendsto (dn_tends (fun k => tφ k z) k) (h.mono fun n hn => hn.2 z)⟩
  -- the numbers
  obtain ⟨r, -, tr⟩ := number hyp (a := c) (M := B) (by
    filter_upwards [hc] with n hn
    rw [abs_of_nonneg (c0 n)]
    exact (le_mul_of_one_le_right (c0 n) (by linarith [Mp n])).trans hn)
  have cB : ∀ᶠ n in (hyp : Filter ℕ), c n ≤ B := by
    filter_upwards [hc] with n hn using (le_mul_of_one_le_right (c0 n) (by linarith [Mp n])).trans hn
  obtain ⟨C₁, C10, n₁, -, h₁⟩ := rs_bound H cs cQ hM hK hg 0 one_pos
  obtain ⟨a, -, ta⟩ := number hyp (a := fun n => c n * (Ph s Q g n 0 / n)) (M := B * C₁) (by
    filter_upwards [cB, ge n₁] with n hn hn'
    rw [abs_mul, abs_of_nonneg (c0 n)]
    exact mul_le_mul hn (h₁ n hn').1 (abs_nonneg _) B0)
  refine ⟨φ, a, r, scφ, tr, fun z => ?_, fun x x₀ hx => ?_⟩
  swap
  · have := moving sm (lc 1) hx (pt x₀)
    simpa only [hf, smul_eq_mul] using this
  -- the equation at the state `z`
  have shift : ∀ w, V (z + w) ≤ c₀ * (1 + 2 * ‖z‖ ^ 2) + 2 * c₀ * ‖w‖ ^ 2 := fun w => by
    refine (H.high _).trans ?_
    have a1 : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      calc _ ≤ (‖z‖ + ‖w‖) ^ 2 := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
    have := mul_le_mul_of_nonneg_left a1 H.c0.le
    linarith
  obtain ⟨D, N, D0, hD⟩ := gen_error (s := s) (Q := Q) cs cQ (θ := 1) zero_le_one (mul_nonneg two_pos.le H.c0.le) z shift
  obtain ⟨C₃, C30, h₃⟩ := bd 3 1 one_pos
  have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ)) hyp (𝓝 0) := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hyp_le
  have t1 : Tendsto (fun n : ℕ => n * (Op s Q (1 / n) (f n) z - f n z) - genM s (fr Q) (f n) z) hyp (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => D * C₃ * √(1 / n)) hyp (𝓝 0) := by
      simpa using ((continuous_sqrt.tendsto 0).comp hz).const_mul (D * C₃)
    refine squeeze_zero_norm' ?_ t
    filter_upwards [ge N, h₃] with n hn h
    exact hD n hn (f n) C₃ h.1.1 h.2
  have t2 := genM_tends s (fr Q) sm cφ z fun k => tφ k z
  -- the same quantity from the equation of the discounted sum
  obtain ⟨n₂, -, h₂⟩ := small H
  obtain ⟨n₃, -, h₃'⟩ := ph_smooth hK hg H.nonneg
  obtain ⟨A, hA⟩ := sc_gr hg H.θ0
  have A0 := gr_nonneg hA
  have t3 : Tendsto (fun n : ℕ => 1 / (n : ℝ) * (c n * Op s Q (1 / n) (ps s Q g n) z)) hyp (𝓝 0) := by
    refine null (B := B * exp (θ₀ * (K / κ)) * exp (θ₀ * V z)) ?_ hz
    filter_upwards [ge n₂, ge n₃, hc] with n m2 m3 hb
    obtain ⟨b0, b1⟩ := h₂ n m2
    have gr : Gr V θ₀ (Mn V θ₀ (ps s Q g n)) (ps s Q g n) := ⟨(h₃' n m3).1.continuous.measurable, fun z => Mn_le (h₃' n m3) H.θ0 z⟩
    have := (it_gr' H cs cQ H.θ0.le le_rfl b0 b1 gr 1).2 z
    rw [Function.iterate_one] at this
    rw [abs_mul, abs_of_nonneg (c0 n)]
    calc _ ≤ c n * (Mn V θ₀ (ps s Q g n) * exp (θ₀ * (K / κ)) * exp (θ₀ * V z)) := mul_le_mul_of_nonneg_left this (c0 n)
      _ = c n * Mn V θ₀ (ps s Q g n) * (exp (θ₀ * (K / κ)) * exp (θ₀ * V z)) := by ring
      _ ≤ B * (exp (θ₀ * (K / κ)) * exp (θ₀ * V z)) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (c0 n)
      _ = _ := by ring
  have t4 : Tendsto (fun n : ℕ => qn n ^ n ^ 3 * (c n * (Op s Q (1 / n))^[n ^ 3] g z)) hyp (𝓝 0) := by
    refine null (B := B * (A * exp (θ₀ * (K / κ)) * exp (θ₀ * V z))) ?_ (late.mono_left hyp_le)
    filter_upwards [ge n₂, cB] with n m2 hb
    obtain ⟨b0, b1⟩ := h₂ n m2
    rw [abs_mul, abs_of_nonneg (c0 n)]
    exact mul_le_mul hb ((it_gr' H cs cQ H.θ0.le le_rfl b0 b1 hA (n ^ 3)).2 z) (abs_nonneg _) B0
  have t5 : Tendsto (fun n : ℕ => n * (Op s Q (1 / n) (f n) z - f n z)) hyp (𝓝 (0 + a - r * g z + 0)) := by
    refine (((t3.add ta).sub (tr.mul_const (g z))).add t4).congr' ?_
    filter_upwards [ge n₂] with n m2
    obtain ⟨b0, b1⟩ := h₂ n m2
    have e := step_eq H cs cQ hg b0 b1 z
    have l : Op s Q (1 / n) (f n) z = c n * Op s Q (1 / n) (ps s Q g n) z := by
      have := congrFun (it_smul (s := s) (Q := Q) (h := 1 / n) (f := ps s Q g n) (c n) 1) z
      simpa only [Function.iterate_one, hf, smul_eq_mul] using this
    have l' : f n z = c n * ps s Q g n z := by rw [hf]; rfl
    rw [l, l']
    linear_combination (-c n) * e
  have := tendsto_nhds_unique t2 ((t5.sub t1).congr fun n => by ring)
  rw [this]; ring

/-- **The sums stay bounded** along the ultrafilter. -/
theorem bounded (D : Data U s Q R S α ζ) (H : Energy s Q V κ K c₀ θ₀ h₀) (hM : Merge s Q V) (hK : Keep s Q V) (hg : SC V g) :
    ∃ B, ∀ᶠ n in (hyp : Filter ℕ), Mn V θ₀ (ps s Q g n) ≤ B := by
  by_contra hn
  push Not at hn
  have cs := D.force.smooth.continuous
  have cQ := D.bQ.1.continuous
  have Mp : ∀ n, 0 ≤ Mn V θ₀ (ps s Q g n) := fun n => Mn_nonneg _ _ _
  have big : ∀ B, ∀ᶠ n in (hyp : Filter ℕ), B < Mn V θ₀ (ps s Q g n) := hn
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun n => 1 / (Mn V θ₀ (ps s Q g n) + 1) := ⟨_, rfl⟩
  have c0 : ∀ n, 0 ≤ c n := fun n => by rw [hc]; have := Mp n; positivity
  have c1 : ∀ n, c n * (Mn V θ₀ (ps s Q g n) + 1) = 1 := fun n => by
    rw [hc]; have := Mp n; field_simp
  obtain ⟨φ, a, r, scφ, tr, eq, tφ⟩ := limit cs cQ H hM hK hg c0 (B := 1) (.of_forall fun n => (c1 n).le)
  have r0 : r = 0 := by
    refine tendsto_nhds_unique tr ?_
    have top : Tendsto (fun n => Mn V θ₀ (ps s Q g n) + 1) hyp atTop := tendsto_atTop.mpr fun B => by
      filter_upwards [big B] with n hn; linarith
    have := top.inv_tendsto_atTop
    rw [hc]; simp only [one_div]; exact this
  -- the limit is constant, hence zero
  have tφ' : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ := MinibatchInstances.test_swap H.c0 H.high (tst scφ)
  have z0 : ∀ z, φ z = 0 := fun z => by
    rw [liouville D tφ' (a := a) (fun z => by rw [eq, r0]; ring) z]
    refine tendsto_nhds_unique (tφ (fun _ => 0) 0 tendsto_const_nhds) ?_
    simp [ps]
  -- the size is almost attained in a ball
  choose x hx using fun n => Mn_near V θ₀ (ps s Q g n)
  have θ0 := H.θ0
  obtain ⟨C, C0, n₁, -, h₁⟩ := size H cs cQ hM hK hg (half_pos θ0)
  have low : ∀ᶠ n in (hyp : Filter ℕ), 1 / 2 * exp (θ₀ * V (x n)) ≤ |c n * ps s Q g n (x n)| := by
    filter_upwards [big 3] with n h3
    rw [abs_mul, abs_of_nonneg (c0 n)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx n) (c0 n))
    have : 1 / 2 ≤ c n * (Mn V θ₀ (ps s Q g n) - 1) := by
      have := c1 n
      have h4 : c n * 2 ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Mn V θ₀ (ps s Q g n) + 1) (c0 n)
        linarith
      linarith
    calc _ ≤ c n * (Mn V θ₀ (ps s Q g n) - 1) * exp (θ₀ * V (x n)) := mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = _ := by ring
  have ball : ∀ᶠ n in (hyp : Filter ℕ), x n ∈ Metric.closedBall (0 : E × E) √(c₀ * (1 + 4 * C / θ₀)) := by
    filter_upwards [low, hyp_le (eventually_ge_atTop n₁)] with n h1 h2
    have a1 : |c n * ps s Q g n (x n)| ≤ C * exp (θ₀ / 2 * V (x n)) := by
      rw [abs_mul, abs_of_nonneg (c0 n)]
      calc _ ≤ c n * (C * (Mn V θ₀ (ps s Q g n) + 1) * exp (θ₀ / 2 * V (x n))) := mul_le_mul_of_nonneg_left (h₁ n h2 _) (c0 n)
        _ = (c n * (Mn V θ₀ (ps s Q g n) + 1)) * (C * exp (θ₀ / 2 * V (x n))) := by ring
        _ = _ := by rw [c1, one_mul]
    have a2 : exp (θ₀ * V (x n)) = exp (θ₀ / 2 * V (x n)) * exp (θ₀ / 2 * V (x n)) := by rw [← exp_add]; congr 1; ring
    have a3 := h1.trans a1
    rw [a2] at a3
    have e0 := exp_pos (θ₀ / 2 * V (x n))
    have a4 : exp (θ₀ / 2 * V (x n)) ≤ 2 * C := by
      refine le_of_mul_le_mul_right ?_ e0
      linarith
    have a5 : V (x n) ≤ 4 * C / θ₀ := by
      rw [le_div_iff₀ θ0]
      have := add_one_le_exp (θ₀ / 2 * V (x n))
      linarith
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ((H.low _).trans ?_)
    have := H.c0
    gcongr
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : E × E) _).ultrafilter_le_nhds (hyp.map x) (by
    rw [le_principal_iff]; exact ball)
  have lim := (tφ x x₀ hx₀).abs
  rw [z0, abs_zero] at lim
  have := ge_of_tendsto lim (low.mono fun n hn => (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (one_le_exp (mul_nonneg θ0.le (H.nonneg (x n))))).trans hn)
  norm_num at this

/-- **The Poisson equation for a friction matrix.** The target is `exp (-U)`, and the friction matrix is `G(x) = Q(x) Q(x)ᵀ` with bounded
derivatives of `Q` and of a right inverse of `Q`. Then `genM s G φ = g - ∫ g` has a smooth solution `φ` for every smooth `g`, both with
derivatives that grow more slowly than every `exp (θ |z|²)`. The hypotheses `H`, `hM` and `hK` are the energy of the chain, the smoothing
and the bounds up to a fixed time. -/
theorem solv (D : Data U s Q R S α ζ) (H : Energy s Q V κ K c₀ θ₀ h₀) (hM : Merge s Q V) (hK : Keep s Q V) :
    Solv s (fr Q) (volume.tilted fun x => -U x) := by
  intro g hg
  have hg' : SC V fun z => -g z := by
    have := (MinibatchInstances.test_swap H.c0 H.low hg).1.smul (-1)
    simpa using this
  obtain ⟨B, hB⟩ := bounded D H hM hK hg'
  obtain ⟨φ, a, r, scφ, tr, eq, -⟩ := limit D.force.smooth.continuous D.bQ.1.continuous H hM hK hg' (c := fun _ => 1)
    (fun _ => zero_le_one) (B := B + 1) (hB.mono fun n hn => by linarith)
  have r1 : r = 1 := tendsto_nhds_unique tr tendsto_const_nhds
  have t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ := MinibatchInstances.test_swap H.c0 H.high (tst scφ)
  have eq' : ∀ z, genM s (fr Q) φ z = a + g z := fun z => by rw [eq, r1]; ring
  have V0 := (ExplSize.quadN (E := E)).nonneg
  have P := prd D
  have := P.prob
  have m := mean0 D t ((SC.const V0 a).add hg.1) eq'
  rw [integral_add (integrable_const _) (P.int _ hg.1)] at m
  simp only [integral_const, probReal_univ, one_smul] at m
  exact ⟨φ, t, fun z => by rw [eq']; linarith⟩

end RTS.FripSolve
