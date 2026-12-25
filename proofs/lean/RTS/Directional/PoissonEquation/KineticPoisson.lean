import RTS.Directional.PoissonEquation.KineticOneStepError

/-!
# The Poisson equation of the kinetic diffusion (paper: `lem:poisson`)

`poisson`: for a smooth test function `g` the equation `gen φ = g - a` has a smooth solution whose
derivatives grow more slowly than `exp (θ V)` for every `θ > 0`. The solution is the limit of `pot n g`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.ChainLimit

open ShiftedNoise KineticChain ChainBounds ChainSmooth Schedules ChainDecay DerivNorm ChainDeriv
  ChainPoisson ChainGenerator SmoothTools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gen_sub (s : E → E) (γ : ℝ) {f g : E × E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : E × E) : gen s γ (fun z => f z - g z) z = gen s γ f z - gen s γ g z := by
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
  rw [gen, gen, gen, lapV, lapV, lapV, e2, e1]
  have : ∀ w : E × E, (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ g) z) w w =
      fderiv ℝ (fderiv ℝ f) z w w - fderiv ℝ (fderiv ℝ g) z w w := fun w => rfl
  simp only [this, sum_sub_distrib]
  change fderiv ℝ f z _ - fderiv ℝ g z _ + _ = _
  ring

theorem gen_const (s : E → E) (γ c : ℝ) (z : E × E) : gen s γ (fun _ => c) z = 0 := by
  have e1 : fderiv ℝ (fun _ : E × E => c) = fun _ => 0 := funext fun z => fderiv_const_apply c
  have e2 : fderiv ℝ (fderiv ℝ fun _ : E × E => c) z = 0 := by rw [e1]; exact fderiv_const_apply _
  rw [gen, lapV, e2, e1]
  have : ∀ w : E × E, (0 : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ) w w = 0 := fun w => rfl
  simp only [this, sum_const_zero, mul_zero, add_zero]
  rfl

/-- The generator is continuous along convergence of the derivatives. -/
theorem gen_tendsto (s : E → E) (γ : ℝ) {f : ℕ → E × E → ℝ} {g : E × E → ℝ} (z : E × E)
    (h : ∀ k, Tendsto (fun n => iteratedFDeriv ℝ k (f n) z) atTop (𝓝 (iteratedFDeriv ℝ k g z))) :
    Tendsto (fun n => gen s γ (f n) z) atTop (𝓝 (gen s γ g z)) := by
  have h1 : ∀ w, Tendsto (fun n => fderiv ℝ (f n) z w) atTop (𝓝 (fderiv ℝ g z w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E × E) ℝ fun _ => w).continuous.tendsto
      _).comp (h 1)
    have e : ∀ f : E × E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E × E) ℝ fun _ => w)
        (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z w := fun f => by
      change iteratedFDeriv ℝ 1 f z (fun _ => w) = _
      rw [iteratedFDeriv_one_apply]
    simpa only [Function.comp_def, e] using this
  have h2 : ∀ w, Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n)) z w w) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ g) z w w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × E) ℝ fun _ => w).continuous.tendsto
      _).comp (h 2)
    have e : ∀ f : E × E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × E) ℝ fun _ => w)
        (iteratedFDeriv ℝ 2 f z) = fderiv ℝ (fderiv ℝ f) z w w := fun f => by
      change iteratedFDeriv ℝ 2 f z (fun _ => w) = _
      rw [iteratedFDeriv_two_apply]
    simpa only [Function.comp_def, e] using this
  exact (h1 _).add ((tendsto_finsetSum _ fun i _ => h2 _).const_mul γ)

variable [MeasurableSpace E] [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {γ : ℝ} {V : E × E → ℝ}
  {κ K θ₀ Cv : ℝ} {n₀ : ℕ} {Γ : Set E}

/-- The normalized sums solve the Poisson equation up to an error that vanishes with the step. -/
theorem near (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {g : E × E → ℝ} (hg : Cls V g) (gΓ : Inv Γ g) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ ≤ θ₀) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧ ∀ n ≥ n₀, ∀ z,
      |gen s γ (pot s γ n g) z + g z - avg s γ n g| ≤ e n * exp (θ * V z) := by
  have L := H.lyap
  obtain ⟨θ', C, θ'0, C0, hC⟩ := gen_error H h0
  have m0 : 0 < min θ' (θ₀ / 4) := lt_min θ'0 (by linarith [L.θ0])
  obtain ⟨A, A0, hA⟩ := pot_bound H hg gΓ 3 m0 (by linarith [min_le_right θ' (θ₀ / 4)])
  obtain ⟨C₁, ρ, C10, ρ0, ρ1, h₁⟩ := pot_step H hg gΓ h0 h1
  refine ⟨fun n => C₁ * ρ ^ n + C * A * √(1 / n), ?_, fun n => by positivity, fun n hn z => ?_⟩
  · have t1 := (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul C₁
    have t2 := ((continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (C * A)
    simpa using t1.add t2
  · have a1 := h₁ n hn z
    have a2 := hC (pot s γ n g) A (hA n hn).1 (fun z => ((hA n hn).2 z).trans (by
      gcongr
      · exact L.nonneg z
      · exact min_le_left _ _)) n hn z
    have b1 := abs_le.mp a1
    have b2 := abs_le.mp a2
    simp only [add_mul]
    exact abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩

theorem tele (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {n : ℕ} (hn : n₀ ≤ n) {θ A : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ θ₀) {d : E × E → ℝ} (hd : Gr V θ A d) (M : ℕ) (z : E × E) :
    Ex s γ n d M z - d z = ∑ j ∈ range M, Ex s γ n (fun y => Ex s γ n d 1 y - d y) j z := by
  have cs := H.force.smooth.continuous
  have L := H.lyap
  have e : ∀ j, Ex s γ n (fun y => Ex s γ n d 1 y - d y) j z = Ex s γ n d (j + 1) z - Ex s γ n d j z :=
    fun j => by
      rw [Ex_sub (hs := cs) L hn h0 h1 (Ex_le cs L hn h0 h1 hd 1) hd, Ex_succ cs L hn h0 h1 hd]
  simp only [e]
  rw [sum_range_sub fun j => Ex s γ n d j z]
  simp [Ex, pth]

theorem pot_inv (hΓ : InvF Γ s) {g : E × E → ℝ} (gΓ : Inv Γ g) (n : ℕ) : Inv Γ (pot s γ n g) :=
  fun a ha z => by simp only [pot, Ex_inv hΓ gΓ n _ a ha z]

theorem pot_cauchy (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {g : E × E → ℝ} (hg : Cls V g) (gΓ : Inv Γ g) :
    LocCauchy fun n z => pot s γ (n + n₀) g z - pot s γ (n + n₀) g 0 := by
  have cs := H.force.smooth.continuous
  have L := H.lyap
  have θ00 := L.θ0
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = θ₀ / 4 := ⟨_, rfl⟩
  have h0 : 0 < θ := by rw [hθ]; linarith
  have h1 : θ ≤ θ₀ := by rw [hθ]; linarith
  obtain ⟨θ', C, θ'0, C0, hC⟩ := gen_error H h0
  have m0 : 0 < min θ' θ := lt_min θ'0 h0
  obtain ⟨A, A0, hA⟩ := pot_bound H hg gΓ 3 m0 (by linarith [min_le_right θ' θ])
  obtain ⟨e, et, e0, he⟩ := near H hg gΓ h0 h1
  obtain ⟨C₁, ρ, C10, ρ0, ρ1, h₁⟩ := size_decay H h0 h1
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  -- the bound for two steps `1/N`, `1/N'` and time `J`
  have key : ∀ N ≥ n₀, ∀ N' ≥ n₀, ∀ (J : ℕ) z,
      |(pot s γ N g z - pot s γ N' g z) - (pot s γ N g 0 - pot s γ N' g 0)| ≤
        (C₁ * (2 * A) * ρ ^ J + J * ((C * (2 * A) * √(1 / N) + e N + e N') * B)) *
          (exp (θ * V z) + exp (θ * V 0)) := by
    intro N hN N' hN' J z
    have N0 : 0 < N := by have := L.n2; omega
    have N0' : (0 : ℝ) < N := by exact_mod_cast N0
    obtain ⟨p1, p2⟩ := hA N hN
    obtain ⟨q1, q2⟩ := hA N' hN'
    let d : E × E → ℝ := fun z => pot s γ N g z - pot s γ N' g z
    have cd : ContDiff ℝ ∞ d := p1.sub q1
    have bd : ∀ η, min θ' θ ≤ η → ∀ z, dn 3 d z ≤ 2 * A * exp (η * V z) := fun η hη z => by
      have : A * exp (min θ' θ * V z) ≤ A * exp (η * V z) := by
        gcongr; exact L.nonneg z
      exact (dn_sub p1 q1 3 z).trans (by linarith [p2 z, q2 z])
    have gd : Gr V θ (2 * A) d := ⟨cd.continuous.measurable, fun z =>
      (norm_le_dn 3 d z).trans (bd θ (min_le_right _ _) z)⟩
    have dΓ : Inv Γ d := fun a ha z => by
      simp only [d, pot_inv H.inv gΓ N a ha z, pot_inv H.inv gΓ N' a ha z]
    obtain ⟨w, hw⟩ : ∃ w, w = C * (2 * A) * √(1 / N) + e N + e N' := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by rw [hw]; have := e0 N; have := e0 N'; positivity
    obtain ⟨a, ha⟩ : ∃ a, a = avg s γ N g - avg s γ N' g := ⟨_, rfl⟩
    have st : ∀ z, |(Ex s γ N d 1 z - d z) - a / N| ≤ w / N * exp (θ * V z) := fun z => by
      have a1 := abs_le.mp (hC d (2 * A) cd (bd θ' (min_le_left _ _)) N hN z)
      have a2 := abs_le.mp (he N hN z)
      have a3 := abs_le.mp (he N' hN' z)
      have a4 := gen_sub s γ p1 q1 z
      have : |N * ((Ex s γ N d 1 z - d z) - a / N)| ≤ w * exp (θ * V z) := by
        have x : N * ((Ex s γ N d 1 z - d z) - a / N) = N * (Ex s γ N d 1 z - d z) - a := by field_simp
        rw [x, hw, ha]
        change gen s γ d z = _ at a4
        rw [a4] at a1
        refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
      rw [abs_mul, abs_of_pos N0'] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ N0']; linarith
    have gd1 := Ex_le cs L hN h0.le h1 gd 1
    have G : Gr V θ (w / N) fun z => (Ex s γ N d 1 z - d z) - a / N :=
      ⟨(gd1.1.sub gd.1).sub_const _, st⟩
    have W1 : ∀ z, 1 ≤ exp (θ * V z) := fun z => one_le_exp (mul_nonneg h0.le (L.nonneg z))
    have g2 : Gr V θ (2 * A * B + 2 * A) fun z => Ex s γ N d 1 z - d z := ⟨gd1.1.sub gd.1, fun z => by
      refine (abs_sub _ _).trans ((add_le_add (gd1.2 z) (gd.2 z)).trans (le_of_eq ?_))
      rw [hB]; ring⟩
    have gc : Gr V θ |a / N| fun _ => a / N := ⟨measurable_const, fun z => by
      have := mul_le_mul_of_nonneg_left (W1 z) (abs_nonneg (a / N)); linarith⟩
    have sm : ∀ z, |Ex s γ N d (J * N) z - d z - J * a| ≤ J * (w * B) * exp (θ * V z) := fun z => by
      have each : ∀ j, |Ex s γ N (fun y => Ex s γ N d 1 y - d y) j z - a / N| ≤
          w / N * B * exp (θ * V z) := fun j => by
        have := (Ex_le cs L hN h0.le h1 G j).2 z
        rw [Ex_sub (hs := cs) L hN h0.le h1 g2 gc, Ex_const, ← hB] at this
        exact this
      rw [tele H hN h0.le h1 gd]
      have x : ∑ j ∈ range (J * N), Ex s γ N (fun y => Ex s γ N d 1 y - d y) j z - J * a =
          ∑ j ∈ range (J * N), (Ex s γ N (fun y => Ex s γ N d 1 y - d y) j z - a / N) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp
      rw [x]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => each j).trans
        (le_of_eq ?_))
      rw [card_range, nsmul_eq_mul]; push_cast; field_simp
    have dec := fun z => h₁ N hN (2 * A) d gd dΓ (J * N) z
    simp only [Nat.mul_div_cancel _ N0] at dec
    have b1 := abs_le.mp (sm z)
    have b2 := abs_le.mp (sm 0)
    have b3 := abs_le.mp (dec z)
    have b4 := abs_le.mp (dec 0)
    rw [← hw]
    change |d z - d 0| ≤ _
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  intro r ε hε
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : E × E) r).exists_bound_of_continuousOn
    (f := fun z => exp (θ * V z) + exp (θ * V 0)) (by have := L.cont; fun_prop)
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
  have x1 : exp (θ * V x) + exp (θ * V 0) ≤ Q := by
    rw [hQ]; exact (le_abs_self _).trans ((hR x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _))
  have c3 : 0 ≤ (J : ℝ) * (C * (2 * A) * √(1 / (m + n₀ : ℕ)) * B) := by positivity
  have c4 : 0 ≤ (J : ℝ) * (C * (2 * A) * √(1 / (n + n₀ : ℕ)) * B) := by positivity
  have x2 : C₁ * (2 * A) * ρ ^ J + J * ((C * (2 * A) * √(1 / (m + n₀ : ℕ)) + e (m + n₀) + e (n + n₀)) * B) ≤
      ε / Q := by
    have h1 : ε / (2 * Q) + 2 * (ε / (4 * Q)) = ε / Q := by field_simp; ring
    have h2 : 0 ≤ (J : ℝ) * (e (m + n₀) * B) := by have := e0 (m + n₀); positivity
    have h3 : 0 ≤ (J : ℝ) * (e (n + n₀) * B) := by have := e0 (n + n₀); positivity
    nlinarith [c1, c2, hJ, h1, h2, h3, c4]
  have eq : (pot s γ (m + n₀) g x - pot s γ (m + n₀) g 0) - (pot s γ (n + n₀) g x - pot s γ (n + n₀) g 0) =
      (pot s γ (m + n₀) g x - pot s γ (n + n₀) g x) - (pot s γ (m + n₀) g 0 - pot s γ (n + n₀) g 0) := by ring
  rw [Real.norm_eq_abs, eq]
  refine k.trans ?_
  calc _ ≤ ε / Q * Q := by gcongr
    _ = ε := by field_simp

theorem Cls_neg {g : E × E → ℝ} (hg : Cls V g) : Cls V fun z => -g z :=
  ⟨hg.1.neg, fun k θ h => by
    obtain ⟨A, A0, hA⟩ := hg.2 k θ h
    exact ⟨A, A0, fun z => by rw [dn_neg hg.1]; exact hA z⟩⟩

/-- **The Poisson equation.** -/
theorem poisson (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {g : E × E → ℝ} (hg : Cls V g) (gΓ : Inv Γ g) :
    ∃ (φ : E × E → ℝ) (a : ℝ), Cls V φ ∧ Inv Γ φ ∧ ∀ z, gen s γ φ z = g z - a := by
  have L := H.lyap
  have θ00 := L.θ0
  have hg' := Cls_neg hg
  have gΓ' : Inv Γ fun z => -g z := fun a ha z => by simp only [gΓ a ha z]
  generalize hf : (fun z => -g z) = f at hg' gΓ'
  let u : ℕ → E × E → ℝ := fun n z => pot s γ (n + n₀) f z - pot s γ (n + n₀) f 0
  -- bounds
  have bd : ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ A, 0 ≤ A ∧ ∀ n, ContDiff ℝ ∞ (u n) ∧
      ∀ z, dn k (u n) z ≤ A * exp (θ * V z) := by
    intro k θ h
    have m0 : 0 < min θ (θ₀ / 4) := lt_min h (by linarith)
    obtain ⟨A, A0, hA⟩ := pot_bound H hg' gΓ' k m0 (by linarith [min_le_right θ (θ₀ / 4)])
    refine ⟨A + A * exp (min θ (θ₀ / 4) * V 0), by positivity, fun n => ?_⟩
    obtain ⟨p1, p2⟩ := hA (n + n₀) (Nat.le_add_left _ _)
    refine ⟨p1.sub contDiff_const, fun z => (dn_sub p1 contDiff_const k z).trans ?_⟩
    rw [dn_const]
    have a1 := (norm_le_dn k _ 0).trans (p2 0)
    rw [Real.norm_eq_abs] at a1
    have a2 : A * exp (min θ (θ₀ / 4) * V z) ≤ A * exp (θ * V z) := by
      gcongr
      · exact L.nonneg z
      · exact min_le_left _ _
    have a3 := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg h.le (L.nonneg z)))
      (by positivity : 0 ≤ A * exp (min θ (θ₀ / 4) * V 0))
    linarith [p2 z]
  have cu : ∀ n, ContDiff ℝ ∞ (u n) := fun n => by
    obtain ⟨A, _, hA⟩ := bd 0 1 one_pos
    exact (hA n).1
  obtain ⟨φ, cφ, hφ⟩ := smooth_limit cu (fun k r => by
    obtain ⟨A, A0, hA⟩ := bd k 1 one_pos
    obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : E × E) r).exists_bound_of_continuousOn
      (f := fun z => A * exp (1 * V z)) (by have := L.cont; fun_prop)
    exact ⟨R, fun n x hx => (le_dn le_rfl (u n) x).trans (((hA n).2 x).trans
      ((le_abs_self _).trans (hR x (Metric.ball_subset_closedBall hx))))⟩) (pot_cauchy H hg' gΓ')
  have val : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (φ z)) := fun z => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E × E) ℝ 0).continuous.tendsto
      _).comp (hφ 0 z)
    exact this
  -- the equation
  obtain ⟨e, et, e0, he⟩ := near H hg' gΓ' θ00 le_rfl
  have ge : ∀ n z, gen s γ (u n) z = gen s γ (pot s γ (n + n₀) f) z := fun n z => by
    have := (bd 0 1 one_pos)
    have cp : ContDiff ℝ ∞ (pot s γ (n + n₀) f) := by
      have := (cu n).add (contDiff_const (c := pot s γ (n + n₀) f 0))
      simpa [u] using this
    have := gen_sub s γ cp (contDiff_const (c := pot s γ (n + n₀) f 0)) z
    rw [gen_const, sub_zero] at this
    exact this
  have lim : ∀ z, Tendsto (fun n => avg s γ (n + n₀) f) atTop (𝓝 (gen s γ φ z + f z)) := fun z => by
    have t1 := (gen_tendsto s γ z fun k => hφ k z).add_const (f z)
    have t2 : Tendsto (fun n => gen s γ (u n) z + f z - avg s γ (n + n₀) f) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by
        simpa using ((et.comp (tendsto_add_atTop_nat n₀)).mul_const (exp (θ₀ * V z))))
      rw [ge]; exact he (n + n₀) (Nat.le_add_left _ _) z
    have := t1.sub t2
    simpa using this
  refine ⟨φ, -(gen s γ φ 0 + f 0), ⟨cφ, fun k θ h => ?_⟩, fun a ha z => ?_, fun z => ?_⟩
  · obtain ⟨A, A0, hA⟩ := bd k θ h
    refine ⟨A, A0, fun z => ?_⟩
    have : Tendsto (fun n => dn k (u n) z) atTop (𝓝 (dn k φ z)) :=
      tendsto_finsetSum _ fun i _ => (hφ i z).norm
    exact le_of_tendsto' this fun n => (hA n).2 z
  · refine tendsto_nhds_unique (val _) ((val z).congr fun n => ?_)
    simp only [u, pot_inv H.inv gΓ' (n + n₀) a ha z]
  · have := tendsto_nhds_unique (lim z) (lim 0)
    have f1 : f z = -g z := by rw [← hf]
    linarith

end RTS.ChainLimit
