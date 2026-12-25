import RTS.Bias.Overdamped.OverdampedOneStep

/-!
# The Poisson equation of the overdamped Langevin diffusion (paper: `prop:langevin-poisson`)

`poisson`: for a smooth test function `g` whose derivatives grow at most exponentially the equation `gen φ = g - a` has a smooth solution whose derivatives
grow at most exponentially. The solution is the limit of `pot n g`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.OverLimit

open ShiftedNoise OverChain OverBounds OverSmooth OverDrift OverDecay DerivNorm OverDeriv OverPotential OverStep SmoothTools
open ChainBounds (Force)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gen_sub (s : E → E) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : E) : gen s (fun z => f z - g z) z = gen s f z - gen s g z := by
  have f1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have g1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have e1 : fderiv ℝ (fun z => f z - g z) = fun z => fderiv ℝ f z - fderiv ℝ g z := funext fun z =>
    fderiv_fun_sub (hf.differentiable (by simp)).differentiableAt
      (hg.differentiable (by simp)).differentiableAt
  have e2 : fderiv ℝ (fderiv ℝ fun z => f z - g z) z =
      fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ g) z := by
    rw [e1]
    exact fderiv_fun_sub (f1.differentiable (by simp)).differentiableAt
      (g1.differentiable (by simp)).differentiableAt
  rw [gen, gen, gen, lap, lap, lap, e2, e1]
  have : ∀ w : E, (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ g) z) w w =
      fderiv ℝ (fderiv ℝ f) z w w - fderiv ℝ (fderiv ℝ g) z w w := fun w => rfl
  simp only [this, sum_sub_distrib]
  change fderiv ℝ f z _ - fderiv ℝ g z _ + _ = _
  ring

theorem gen_const (s : E → E) (c : ℝ) (z : E) : gen s (fun _ => c) z = 0 := by
  have e1 : fderiv ℝ (fun _ : E => c) = fun _ => 0 := funext fun z => fderiv_const_apply c
  have e2 : fderiv ℝ (fderiv ℝ fun _ : E => c) z = 0 := by rw [e1]; exact fderiv_const_apply _
  rw [gen, lap, e2, e1]
  have : ∀ w : E, (0 : E →L[ℝ] E →L[ℝ] ℝ) w w = 0 := fun w => rfl
  simp only [this, sum_const_zero, add_zero]
  rfl

/-- The generator is continuous along convergence of the derivatives. -/
theorem gen_tendsto (s : E → E) {f : ℕ → E → ℝ} {g : E → ℝ} (z : E)
    (h : ∀ k, Tendsto (fun n => iteratedFDeriv ℝ k (f n) z) atTop (𝓝 (iteratedFDeriv ℝ k g z))) :
    Tendsto (fun n => gen s (f n) z) atTop (𝓝 (gen s g z)) := by
  have h1 : ∀ w, Tendsto (fun n => fderiv ℝ (f n) z w) atTop (𝓝 (fderiv ℝ g z w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ fun _ => w).continuous.tendsto
      _).comp (h 1)
    have e : ∀ f : E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ fun _ => w)
        (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z w := fun f => by
      change iteratedFDeriv ℝ 1 f z (fun _ => w) = _
      rw [iteratedFDeriv_one_apply]
    simpa only [Function.comp_def, e] using this
  have h2 : ∀ w, Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n)) z w w) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ g) z w w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ fun _ => w).continuous.tendsto
      _).comp (h 2)
    have e : ∀ f : E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ fun _ => w)
        (iteratedFDeriv ℝ 2 f z) = fderiv ℝ (fderiv ℝ f) z w w := fun f => by
      change iteratedFDeriv ℝ 2 f z (fun _ => w) = _
      rw [iteratedFDeriv_two_apply]
    simpa only [Function.comp_def, e] using this
  exact (h1 _).add (tendsto_finsetSum _ fun i _ => h2 _)
variable [MeasurableSpace E] [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {κ K θ₀ : ℝ} {n₀ : ℕ}

/-- The normalized sums solve the Poisson equation up to an error that vanishes with the step. -/
theorem near (hs : Force s S) (L : Dr s κ K θ₀ n₀) {θ' θ C a : ℝ} (t0 : 0 < θ') (tθ : θ' ≤ θ) (C0 : 0 ≤ C) (hC : Err s θ' θ C) (h1 : 2 * θ' ≤ θ₀) (h2 : θ ≤ θ₀)
    {g : E → ℝ} (hg : Cx g) (ha : ∀ z, dn 3 g z ≤ a * exp (θ' * V z)) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧ ∀ n ≥ n₀, ∀ z,
      |gen s (pot s n g) z + g z - avg s n g| ≤ e n * exp (θ * V z) := by
  have a0 : 0 ≤ a := nonneg_of_mul_nonneg_left ((dn_nonneg 3 g 0).trans (ha 0)) (exp_pos _)
  have hA' : Gr θ a g := ⟨hg.1.continuous.measurable, fun z => (norm_le_dn 3 g z).trans ((ha z).trans (by
    have := V_nonneg z
    gcongr))⟩
  obtain ⟨A, A0, hA⟩ := pot_bound hs L hg 3 t0 h1 ha
  obtain ⟨C₁, ρ, C10, ρ0, ρ1, h₁⟩ := pot_step hs L hA' (t0.trans_le tθ) h2
  refine ⟨fun n => C₁ * ρ ^ n + C * A * √(1 / n), ?_, fun n => by positivity, fun n hn z => ?_⟩
  · have t1 := (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul C₁
    have t2 := ((continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (C * A)
    simpa using t1.add t2
  · have a1 := h₁ n hn z
    have a2 := hC (pot s n g) A (hA n hn).1 (hA n hn).2 n (by have := L.n2; omega) z
    have b1 := abs_le.mp a1
    have b2 := abs_le.mp a2
    simp only [add_mul]
    exact abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩

theorem tele (hs : Force s S) (L : Dr s κ K θ₀ n₀) {n : ℕ} (hn : n₀ ≤ n) {θ A : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ θ₀) {d : E → ℝ} (hd : Gr θ A d) (M : ℕ) (z : E) :
    Ex s n d M z - d z = ∑ j ∈ range M, Ex s n (fun y => Ex s n d 1 y - d y) j z := by
  have cs := hs.smooth.continuous
  have e : ∀ j, Ex s n (fun y => Ex s n d 1 y - d y) j z = Ex s n d (j + 1) z - Ex s n d j z :=
    fun j => by
      rw [Ex_sub (hs := cs) L hn h0 h1 (Ex_le cs L hn h0 h1 hd 1) hd, Ex_succ cs L hn h0 h1 hd]
  simp only [e]
  rw [sum_range_sub fun j => Ex s n d j z]
  simp [Ex, pth]

/-- The normalized sums for different steps are close to each other on bounded sets, up to constants. -/
theorem pot_cauchy (hs : Force s S) (L : Dr s κ K θ₀ n₀) {θ' θ C a : ℝ} (t0 : 0 < θ') (tθ : θ' ≤ θ) (C0 : 0 ≤ C) (hC : Err s θ' θ C) (ht : 2 * θ' ≤ θ₀) (h1 : θ ≤ θ₀)
    {g : E → ℝ} (hg : Cx g) (ha : ∀ z, dn 3 g z ≤ a * exp (θ' * V z)) :
    LocCauchy fun n z => pot s (n + n₀) g z - pot s (n + n₀) g 0 := by
  have cs := hs.smooth.continuous
  have θ00 := L.θ0
  have h0 : 0 < θ := t0.trans_le tθ
  obtain ⟨A, A0, hA⟩ := pot_bound hs L hg 3 t0 ht ha
  obtain ⟨e, et, e0, he⟩ := near hs L t0 tθ C0 hC ht h1 hg ha
  obtain ⟨C₁, ρ, C10, ρ0, ρ1, h₁⟩ := size_decay hs L h0 h1
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  -- the bound for two steps `1/N`, `1/N'` and time `J`
  have key : ∀ N ≥ n₀, ∀ N' ≥ n₀, ∀ (J : ℕ) z,
      |(pot s N g z - pot s N' g z) - (pot s N g 0 - pot s N' g 0)| ≤
        (C₁ * (2 * A) * ρ ^ J + J * ((C * (2 * A) * √(1 / N) + e N + e N') * B)) *
          (exp (θ * V z) + exp (θ * V (0 : E))) := by
    intro N hN N' hN' J z
    have N0 : 0 < N := by have := L.n2; omega
    have N0' : (0 : ℝ) < N := by exact_mod_cast N0
    obtain ⟨p1, p2⟩ := hA N hN
    obtain ⟨q1, q2⟩ := hA N' hN'
    let d : E → ℝ := fun z => pot s N g z - pot s N' g z
    have cd : ContDiff ℝ ∞ d := p1.sub q1
    have bd : ∀ η, θ' ≤ η → ∀ z, dn 3 d z ≤ 2 * A * exp (η * V z) := fun η hη z => by
      have : A * exp (θ' * V z) ≤ A * exp (η * V z) := by
        gcongr; exact V_nonneg z
      exact (dn_sub p1 q1 3 z).trans (by linarith [p2 z, q2 z])
    have gd : Gr θ (2 * A) d := ⟨cd.continuous.measurable, fun z =>
      (norm_le_dn 3 d z).trans (bd θ tθ z)⟩
    obtain ⟨w, hw⟩ : ∃ w, w = C * (2 * A) * √(1 / N) + e N + e N' := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by rw [hw]; have := e0 N; have := e0 N'; positivity
    obtain ⟨a, ha⟩ : ∃ a, a = avg s N g - avg s N' g := ⟨_, rfl⟩
    have st : ∀ z, |(Ex s N d 1 z - d z) - a / N| ≤ w / N * exp (θ * V z) := fun z => by
      have a1 := abs_le.mp (hC d (2 * A) cd (bd θ' le_rfl) N (by omega) z)
      have a2 := abs_le.mp (he N hN z)
      have a3 := abs_le.mp (he N' hN' z)
      have a4 := gen_sub s p1 q1 z
      have : |N * ((Ex s N d 1 z - d z) - a / N)| ≤ w * exp (θ * V z) := by
        have x : N * ((Ex s N d 1 z - d z) - a / N) = N * (Ex s N d 1 z - d z) - a := by field_simp
        rw [x, hw, ha]
        change gen s d z = _ at a4
        rw [a4] at a1
        refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
      rw [abs_mul, abs_of_pos N0'] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ N0']; linarith
    have gd1 := Ex_le cs L hN h0.le h1 gd 1
    have G : Gr θ (w / N) fun z => (Ex s N d 1 z - d z) - a / N :=
      ⟨(gd1.1.sub gd.1).sub_const _, st⟩
    have W1 : ∀ z : E, 1 ≤ exp (θ * V z) := fun z => one_le_exp (mul_nonneg h0.le (V_nonneg z))
    have g2 : Gr θ (2 * A * B + 2 * A) fun z => Ex s N d 1 z - d z := ⟨gd1.1.sub gd.1, fun z => by
      refine (abs_sub _ _).trans ((add_le_add (gd1.2 z) (gd.2 z)).trans (le_of_eq ?_))
      rw [hB]; ring⟩
    have gc : Gr θ |a / N| fun _ => a / N := ⟨measurable_const, fun z => by
      have := mul_le_mul_of_nonneg_left (W1 z) (abs_nonneg (a / N)); linarith⟩
    have sm : ∀ z, |Ex s N d (J * N) z - d z - J * a| ≤ J * (w * B) * exp (θ * V z) := fun z => by
      have each : ∀ j, |Ex s N (fun y => Ex s N d 1 y - d y) j z - a / N| ≤
          w / N * B * exp (θ * V z) := fun j => by
        have := (Ex_le cs L hN h0.le h1 G j).2 z
        rw [Ex_sub (hs := cs) L hN h0.le h1 g2 gc, Ex_const, ← hB] at this
        exact this
      rw [tele hs L hN h0.le h1 gd]
      have x : ∑ j ∈ range (J * N), Ex s N (fun y => Ex s N d 1 y - d y) j z - J * a =
          ∑ j ∈ range (J * N), (Ex s N (fun y => Ex s N d 1 y - d y) j z - a / N) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp
      rw [x]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => each j).trans
        (le_of_eq ?_))
      rw [card_range, nsmul_eq_mul]; push_cast; field_simp
    have dec := fun z => h₁ N hN (2 * A) d gd (J * N) z
    simp only [Nat.mul_div_cancel _ N0] at dec
    have b1 := abs_le.mp (sm z)
    have b2 := abs_le.mp (sm 0)
    have b3 := abs_le.mp (dec z)
    have b4 := abs_le.mp (dec 0)
    rw [← hw]
    change |d z - d 0| ≤ _
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  intro r ε hε
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (f := fun z => exp (θ * V z) + exp (θ * V (0 : E))) (by have := V_cont (E := E); fun_prop)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max R 1 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; exact lt_max_of_lt_right one_pos
  have t1 : Tendsto (fun J : ℕ => C₁ * (2 * A) * ρ ^ J) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul (C₁ * (2 * A))
  obtain ⟨J, hJ⟩ := (t1.eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * Q)))).exists
  have t2 : Tendsto (fun N : ℕ => J * ((C * (2 * A) * √(1 / N) + 2 * e N) * B)) atTop (𝓝 0) := by
    have := ((((continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul
      (C * (2 * A))).add (et.const_mul 2)).mul_const B |>.const_mul (J : ℝ)
    simpa using this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (t2.eventually (gt_mem_nhds (by positivity : 0 < ε / (4 * Q))))
  refine ⟨N₁, fun m hm n hn x hx => ?_⟩
  have k := key (m + n₀) (Nat.le_add_left _ _) (n + n₀) (Nat.le_add_left _ _) J x
  have c1 := hN₁ (m + n₀) (by omega)
  have c2 := hN₁ (n + n₀) (by omega)
  have x1 : exp (θ * V x) + exp (θ * V (0 : E)) ≤ Q := by
    rw [hQ]; exact (le_abs_self _).trans ((hR x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _))
  have c3 : 0 ≤ (J : ℝ) * (C * (2 * A) * √(1 / (m + n₀ : ℕ)) * B) := by positivity
  have c4 : 0 ≤ (J : ℝ) * (C * (2 * A) * √(1 / (n + n₀ : ℕ)) * B) := by positivity
  have x2 : C₁ * (2 * A) * ρ ^ J + J * ((C * (2 * A) * √(1 / (m + n₀ : ℕ)) + e (m + n₀) + e (n + n₀)) * B) ≤
      ε / Q := by
    have h1 : ε / (2 * Q) + 2 * (ε / (4 * Q)) = ε / Q := by field_simp; ring
    have h2 : 0 ≤ (J : ℝ) * (e (m + n₀) * B) := by have := e0 (m + n₀); positivity
    have h3 : 0 ≤ (J : ℝ) * (e (n + n₀) * B) := by have := e0 (n + n₀); positivity
    nlinarith [c1, c2, hJ, h1, h2, h3, c4]
  have eq : (pot s (m + n₀) g x - pot s (m + n₀) g 0) - (pot s (n + n₀) g x - pot s (n + n₀) g 0) =
      (pot s (m + n₀) g x - pot s (n + n₀) g x) - (pot s (m + n₀) g 0 - pot s (n + n₀) g 0) := by ring
  rw [Real.norm_eq_abs, eq]
  refine k.trans ?_
  calc _ ≤ ε / Q * Q := by gcongr
    _ = ε := by field_simp

theorem Cx_neg {g : E → ℝ} (hg : Cx g) : Cx fun z => -g z :=
  ⟨hg.1.neg, fun k => by
    obtain ⟨A, B, A0, B0, hA⟩ := hg.2 k
    exact ⟨A, B, A0, B0, fun z => by rw [dn_neg hg.1]; exact hA z⟩⟩

/-- Bounds for all large members of a sequence of smooth functions give bounds for the whole sequence, on every ball. -/
theorem bound_all {f : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n)) {k : ℕ} {r : ℝ}
    (hb : ∃ B, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B) :
    ∃ B, ∀ n, ∀ x ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B := by
  obtain ⟨B, N, hB⟩ := hb
  induction N generalizing B with
  | zero => exact ⟨B, fun n => hB n (Nat.zero_le n)⟩
  | succ N ih =>
    obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
      ((hf N).continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
    refine ih (max B R) fun n hn x hx => ?_
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [← h]; exact (hR x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)
    · exact (hB n h x hx).trans (le_max_left _ _)

/-- **The Poisson equation.** The hypothesis `hD` is the drift condition for every weight, see `OverDrift.drift_exists`. -/
theorem poisson (hs : Force s S) (hD : ∀ θ₀ : ℝ, 0 < θ₀ → ∃ κ K : ℝ, ∃ n₀ : ℕ, Dr s κ K θ₀ n₀) {g : E → ℝ} (hg : Cx g) :
    ∃ (φ : E → ℝ) (a : ℝ), Cx φ ∧ ∀ z, gen s φ z = g z - a := by
  have hg' := Cx_neg hg
  generalize hf : (fun z => -g z) = f at hg'
  -- a positive exponent for every order
  have ex : ∀ k, ∃ a θ, 0 ≤ a ∧ 0 < θ ∧ ∀ z, dn k f z ≤ a * exp (θ * V z) := fun k => by
    obtain ⟨A, B, A0, B0, hA⟩ := hg'.2 k
    refine ⟨A, B + 1, A0, by linarith, fun z => (hA z).trans ?_⟩
    have := V_nonneg z
    gcongr; linarith
  obtain ⟨a, θ', a0, t0, ha⟩ := ex 3
  obtain ⟨θ, C, tθ, C0, hC⟩ := gen_error hs t0.le
  obtain ⟨κ, K, n₀, L⟩ := hD (2 * θ' + θ) (by linarith)
  have h1 : 2 * θ' ≤ 2 * θ' + θ := by linarith
  have h2 : θ ≤ 2 * θ' + θ := by linarith
  let u : ℕ → E → ℝ := fun n z => pot s (n + n₀) f z - pot s (n + n₀) f 0
  obtain ⟨A₃, -, hA₃⟩ := pot_bound hs L hg' 3 t0 h1 ha
  have cp : ∀ n, ContDiff ℝ ∞ (pot s (n + n₀) f) := fun n => (hA₃ (n + n₀) (Nat.le_add_left _ _)).1
  have cu : ∀ n, ContDiff ℝ ∞ (u n) := fun n => (cp n).sub contDiff_const
  -- bounds
  have bd : ∀ k : ℕ, ∃ A B : ℝ, ∃ N : ℕ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n ≥ N, ∀ z, dn k (u n) z ≤ A * exp (B * V z) := by
    intro k
    obtain ⟨b, η, b0, η0, hb⟩ := ex k
    obtain ⟨κ', K', N, L'⟩ := hD (2 * η) (by linarith)
    obtain ⟨A, A0, hA⟩ := pot_bound hs L' hg' k η0 le_rfl hb
    refine ⟨A + A * exp (η * V (0 : E)), η, N, by positivity, η0.le, fun n hn z => ?_⟩
    obtain ⟨p1, p2⟩ := hA (n + n₀) (by omega)
    refine (dn_sub p1 contDiff_const k z).trans ?_
    rw [dn_cst]
    have a1 := (norm_le_dn k _ 0).trans (p2 0)
    rw [Real.norm_eq_abs] at a1
    have a3 := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg η0.le (V_nonneg z))) (by positivity : 0 ≤ A * exp (η * V (0 : E)))
    linarith [p2 z]
  obtain ⟨φ, cφ, hφ⟩ := smooth_limit cu (fun k r => bound_all cu (by
    obtain ⟨A, B, N, A0, B0, hA⟩ := bd k
    obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
      (f := fun z => A * exp (B * V z)) (by have := V_cont (E := E); fun_prop)
    exact ⟨R, N, fun n hn x hx => (le_dn le_rfl (u n) x).trans ((hA n hn x).trans
      ((le_abs_self _).trans (hR x (Metric.ball_subset_closedBall hx))))⟩)) (pot_cauchy hs L t0 tθ C0 hC h1 h2 hg' ha)
  -- the equation
  obtain ⟨e, et, e0, he⟩ := near hs L t0 tθ C0 hC h1 h2 hg' ha
  have ge : ∀ n z, gen s (u n) z = gen s (pot s (n + n₀) f) z := fun n z => by
    have := gen_sub s (cp n) (contDiff_const (c := pot s (n + n₀) f 0)) z
    rw [gen_const, sub_zero] at this
    exact this
  have lim : ∀ z, Tendsto (fun n => avg s (n + n₀) f) atTop (𝓝 (gen s φ z + f z)) := fun z => by
    have t1 := (gen_tendsto s z fun k => hφ k z).add_const (f z)
    have t2 : Tendsto (fun n => gen s (u n) z + f z - avg s (n + n₀) f) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by
        simpa using ((et.comp (tendsto_add_atTop_nat n₀)).mul_const (exp (θ * V z))))
      rw [ge]; exact he (n + n₀) (Nat.le_add_left _ _) z
    have := t1.sub t2
    simpa using this
  refine ⟨φ, -(gen s φ 0 + f 0), ⟨cφ, fun k => ?_⟩, fun z => ?_⟩
  · obtain ⟨A, B, N, A0, B0, hA⟩ := bd k
    refine ⟨A, B, A0, B0, fun z => ?_⟩
    have : Tendsto (fun n => dn k (u n) z) atTop (𝓝 (dn k φ z)) :=
      tendsto_finsetSum _ fun i _ => (hφ i z).norm
    exact le_of_tendsto this (eventually_atTop.mpr ⟨N, fun n hn => hA n hn z⟩)
  · have := tendsto_nhds_unique (lim z) (lim 0)
    have f1 : f z = -g z := by rw [← hf]
    linarith

end RTS.OverLimit
