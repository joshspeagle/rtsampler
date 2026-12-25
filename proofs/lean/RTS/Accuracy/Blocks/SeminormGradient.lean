import RTS.Accuracy.Blocks.SeminormCoupling
import RTS.Accuracy.Blocks.BlockPoisson

/-!
# The velocity gradient of a solution in a seminorm (paper: `thm:delocal`)

`BlkCouple` bounds the sum of the differences of the expectations of a function `f` of the position along two copies of the chain. Here this
bound passes to the solutions of the Poisson equation `gen φ = f - c`.
* `along`: along the chain with the step `1 / n`, `φ` changes by the sum of `(f - c) / n`, up to an error of order `n^(-1/2)`.
* `diff_le`: so a bound for these sums for all steps and all times is a bound for `φ z' - φ z`, for every solution `φ`.
* `lip`, `grad`: under the condition `Dom` every solution satisfies `|φ z' - φ z| ≤ γ ν(x' - x) + ν(v' - v)` and `|e · ∇_v φ| ≤ ν e` (`Bnd`).
* `semi_size`: with the second bound the bias coefficient of Algorithm 2 is at most the mean of `ν` of the field `W₀ + X`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkGrad

open KineticChain Schedules ChainPoisson ShiftedNoise ChainDecay ChainGenerator ChainLimit DerivNorm BlkCouple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : E → E} {γ : ℝ} {S : ℕ → ℝ} {V : E × E → ℝ} {κ K θ₀ Cv : ℝ} {n₀ : ℕ} {Γ : Set E}

/-- **A solution along the chain**: after `J n` steps of size `1 / n` the mean of `φ` has changed by the sum of the means of `(g - c) / n`,
up to an error that vanishes as `n → ∞` for every fixed time `J`. -/
theorem along (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {φ g : E × E → ℝ} (hφ : Cls V φ) (hg : Cls V g) {c : ℝ}
    (e : ∀ z, gen s γ φ z = g z - c) : ∃ C, 0 ≤ C ∧ ∀ n ≥ n₀, ∀ (J : ℕ) z,
      |Ex s γ n φ (J * n) z - φ z - ∑ j ∈ range (J * n), 1 / (n : ℝ) * (Ex s γ n g j z - c)| ≤
        J * (C * √(1 / n)) * exp (θ₀ * V z) := by
  have cs := H.force.smooth.continuous
  have L := H.lyap
  have θ00 := L.θ0
  obtain ⟨θ', C, θ'0, C0, hC⟩ := gen_error H θ00
  obtain ⟨A, A0, hA⟩ := hφ.2 3 θ' θ'0
  obtain ⟨A₁, A10, G1⟩ := hφ.gr θ00
  obtain ⟨A₂, A20, G2⟩ := hg.gr θ00
  obtain ⟨B, hB⟩ : ∃ B, B = exp (θ₀ * (K / κ)) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact exp_pos _
  refine ⟨C * A * B, by positivity, fun n hn J z => ?_⟩
  have N0 : 0 < n := by have := L.n2; omega
  have N0' : (0 : ℝ) < n := by exact_mod_cast N0
  have W1 : ∀ z, 1 ≤ exp (θ₀ * V z) := fun z => one_le_exp (mul_nonneg θ00.le (L.nonneg z))
  have gd1 := Ex_le cs L hn θ00.le le_rfl G1 1
  -- one step
  have st : ∀ z, |(Ex s γ n φ 1 z - φ z) - 1 / (n : ℝ) * (g z - c)| ≤ C * A * √(1 / n) / n * exp (θ₀ * V z) := fun z => by
    have a := hC φ A hφ.1 hA n hn z
    rw [e] at a
    have x : (Ex s γ n φ 1 z - φ z) - 1 / (n : ℝ) * (g z - c) = 1 / (n : ℝ) * (n * (Ex s γ n φ 1 z - φ z) - (g z - c)) := by field_simp
    rw [x, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by ring)
  have g2 : Gr V θ₀ (A₁ * B + A₁) fun z => Ex s γ n φ 1 z - φ z := ⟨gd1.1.sub G1.1, fun z => by
    refine (abs_sub _ _).trans ((add_le_add (gd1.2 z) (G1.2 z)).trans (le_of_eq ?_))
    rw [hB]; ring⟩
  have g3 : Gr V θ₀ (1 / (n : ℝ) * (A₂ + |c|)) fun z => 1 / (n : ℝ) * (g z - c) := ⟨(G2.1.sub_const c).const_mul _, fun z => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left (W1 z) (abs_nonneg c)
    linarith [G2.2 z]⟩
  have G : Gr V θ₀ (C * A * √(1 / n) / n) fun z => (Ex s γ n φ 1 z - φ z) - 1 / (n : ℝ) * (g z - c) := ⟨g2.1.sub g3.1, st⟩
  -- the later steps
  have each : ∀ j, |Ex s γ n (fun y => Ex s γ n φ 1 y - φ y) j z - 1 / (n : ℝ) * (Ex s γ n g j z - c)| ≤
      C * A * √(1 / n) / n * B * exp (θ₀ * V z) := fun j => by
    have a := (Ex_le cs L hn θ00.le le_rfl G j).2 z
    have b : Ex s γ n (fun z => 1 / (n : ℝ) * (g z - c)) j z = 1 / (n : ℝ) * (Ex s γ n g j z - c) := by
      have i := integrable_pth cs L hn θ00.le le_rfl G2 z j
      rw [Ex, integral_const_mul, integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
    rw [Ex_sub (hs := cs) L hn θ00.le le_rfl g2 g3, b, ← hB] at a
    exact a
  rw [tele H hn θ00.le le_rfl G1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => each j).trans (le_of_eq ?_))
  rw [card_range, nsmul_eq_mul]; push_cast; field_simp

/-- **A bound for the sums is a bound for the solution.** If the sums of the differences of the expectations of `g` from the starts `z` and
`z'` are at most `β` for all small steps and all times, then `|φ z' - φ z| ≤ β` for every solution `φ`. -/
theorem diff_le (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) {φ g : E × E → ℝ} (hφ : Cls V φ) (iφ : Inv Γ φ) (hg : Cls V g) {c : ℝ}
    (e : ∀ z, gen s γ φ z = g z - c) {z z' : E × E} {β : ℝ} {n₁ : ℕ}
    (hb : ∀ n ≥ n₁, ∀ N : ℕ, |∑ m ∈ range N, 1 / (n : ℝ) * (Ex s γ n g m z' - Ex s γ n g m z)| ≤ β) : |φ z' - φ z| ≤ β := by
  have L := H.lyap
  have θ00 := L.θ0
  obtain ⟨C, C0, hC⟩ := along H hφ hg e
  obtain ⟨C₁, ρ, C10, ρ0, ρ1, h₁⟩ := size_decay H θ00 le_rfl
  obtain ⟨A, A0, G⟩ := hφ.gr θ00
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = exp (θ₀ * V z') + exp (θ₀ * V z) := ⟨_, rfl⟩
  have key : ∀ (J : ℕ), ∀ n ≥ max n₀ n₁, |φ z' - φ z| ≤ C₁ * A * ρ ^ J * Q + β + J * (C * √(1 / n)) * Q := fun J n hn => by
    have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
    have N0 : 0 < n := by have := L.n2; omega
    have a1 := abs_le.mp (hC n hn0 J z)
    have a2 := abs_le.mp (hC n hn0 J z')
    have b1 := h₁ n hn0 A φ G iφ (J * n) z
    have b2 := h₁ n hn0 A φ G iφ (J * n) z'
    rw [Nat.mul_div_cancel _ N0] at b1 b2
    have b1 := abs_le.mp b1
    have b2 := abs_le.mp b2
    have d := abs_le.mp (hb n ((le_max_right _ _).trans hn) (J * n))
    have f : ∑ m ∈ range (J * n), 1 / (n : ℝ) * (Ex s γ n g m z' - Ex s γ n g m z) =
        ∑ j ∈ range (J * n), 1 / (n : ℝ) * (Ex s γ n g j z' - c) - ∑ j ∈ range (J * n), 1 / (n : ℝ) * (Ex s γ n g j z - c) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [f] at d
    rw [hQ]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2, d.1, d.2]
  have l1 : ∀ J : ℕ, |φ z' - φ z| ≤ C₁ * A * ρ ^ J * Q + β := fun J => by
    have t : Tendsto (fun n : ℕ => C₁ * A * ρ ^ J * Q + β + J * (C * √(1 / n)) * Q) atTop (𝓝 (C₁ * A * ρ ^ J * Q + β)) := by
      have := ((((continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul C).const_mul (J : ℝ)).mul_const Q
        |>.const_add (C₁ * A * ρ ^ J * Q + β)
      simpa using this
    exact ge_of_tendsto t (eventually_atTop.mpr ⟨_, key J⟩)
  have t : Tendsto (fun J : ℕ => C₁ * A * ρ ^ J * Q + β) atTop (𝓝 β) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul (C₁ * A)).mul_const Q |>.add_const β
  exact ge_of_tendsto' t l1

/-! ### The whole space -/

section space

open StepExpansion MinibatchBias MinibatchTheorem MinibatchInstances ExplGrad ExplNoise ExplFull ExplAlgo NfxBias AlgoTwo TargetLaw BatchVar
  BlkGeom BlkAlgo
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx half_batch batch_ok bd_av bd_Rb BD)
open ExplSize (quadN)

variable {U : E → ℝ} {ν : Seminorm ℝ E} {l : E → ℝ}

/-- **Every solution is Lipschitz in the seminorm.** If the score satisfies the condition `Dom` and `f` changes by at most `l`, then every
solution `φ` of the Poisson equation for `f` satisfies `|φ z' - φ z| ≤ γ ν(x' - x) + ν(v' - v)`. -/
theorem lip (p : Pot U s) (γ0 : 0 < γ) (D : Dom s γ ν l) {φ : E × E → ℝ} {f : E → ℝ} {c : ℝ}
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (hl : ∀ x y, |f y - f x| ≤ l (y - x)) (z z' : E × E) :
    |φ z' - φ z| ≤ γ * ν (z'.1 - z.1) + ν (z'.2 - z.2) := by
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨α, ζ, α0, inw⟩ := p.inward
  obtain ⟨c₁, G⟩ := good_space γ0 p.smooth p.grad hs α0 inw
  obtain ⟨g', W, S', a, κ, K, L, C, c', T, hc, q1, q2⟩ := G
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  have t1 := test_swap hc q2 t
  have t2 := test_swap hc q2 hf
  refine diff_le Y t1.1.cls t1.2 t2.1.cls e (n₁ := max n₀ ⌈γ⌉₊) fun n hn N => ?_
  exact Ex_sum Y D t2.1.cls (fun z z' => hl z.1 z'.1) ((le_max_left _ _).trans hn)
    ((Nat.le_ceil γ).trans (by exact_mod_cast (le_max_right _ _).trans hn)) z z' N

/-- **A bound for the velocity gradient**: `|u · ∇_v φ| ≤ ν u` at every point, for every solution `φ` of the Poisson equation for `f`. -/
def Bnd (s : E → E) (γ : ℝ) (f : E → ℝ) (ν : Seminorm ℝ E) : Prop :=
  ∀ (φ : E × E → ℝ) (c : ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → (∀ z, gen s γ φ z = f z.1 - c) → ∀ z u, |⟪gv φ z, u⟫| ≤ ν u

/-- **The velocity gradient of every solution** in the seminorm, at every point. -/
theorem grad (p : Pot U s) (γ0 : 0 < γ) (D : Dom s γ ν l) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) (hl : ∀ x y, |f y - f x| ≤ l (y - x)) : Bnd s γ f ν := by
  intro φ c t e z u
  have d : Differentiable ℝ φ := t.1.1.differentiable (by simp)
  have h : HasDerivAt (fun r : ℝ => φ (z + r • ((0 : E), u))) (fderiv ℝ φ z (0, u)) 0 := by
    have a : HasDerivAt (fun r : ℝ => z + r • ((0 : E), u)) ((0 : E), u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : E), u)).const_add z
    have := (d (z + (0 : ℝ) • ((0 : E), u))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) a
    simp only [zero_smul, add_zero] at this
    exact this
  rw [gv_inner, ← Real.norm_eq_abs]
  refine h.le_of_lip' (apply_nonneg ν u) (.of_forall fun r => ?_)
  have k := lip p γ0 D t hf e hl z (z + r • ((0 : E), u))
  have e1 : (z + r • ((0 : E), u)).1 - z.1 = 0 := by simp
  have e2 : (z + r • ((0 : E), u)).2 - z.2 = r • u := by simp
  rw [e1, e2, map_zero, mul_zero, zero_add, map_smul_eq_mul, mul_comm] at k
  simpa using k

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- **The bias of Algorithm 2 in a seminorm**, for a target `π ∝ exp (-U)` with the score `s`, and for every seminorm `ν` that bounds the
velocity gradient of the solutions for `f`. The bounds are means of `ν` of the fields `X` and `W₀ + X` of the bias over the stationary law
of the diffusion. `b₀` is the coefficient of the full-gradient chain and `b` the one of Algorithm 2. The largest step `h₁` does not depend
on `f` and on the seminorm. -/
theorem semi_size {w : ι → ℝ} {ξ : ι → E → E} {κ : ℝ} (p : Pot U s) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w i • ξ i x = 0)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {P : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure P]
    (hP : ∀ b, P.real {b} = pp (pr w) b) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) P
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ (f : E → ℝ) (ν : Seminorm ℝ E), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → Bnd s γ f ν → ∃ b₀ b : ℝ,
      Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
      Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) P
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ f b ∧
      SC (fun z : E × E => ‖z‖ ^ 2) (X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) P) ∧
      SC (fun z : E × E => ‖z‖ ^ 2) (fun z => W0 s z + X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) P z) ∧
      (∃ φ : E × E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
        ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -U x) ∧
      |b - b₀| ≤ ∫ z, ν (X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) P z) ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ∧
      |b| ≤ ∫ z, ν (W0 s z + X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) P z)
          ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := by
  obtain ⟨M', h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (mz x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hP
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨α, ζ, α0, inw⟩ := p.inward
  obtain ⟨h₁, h10, O, F⟩ := NfxBias.space γ0 p.smooth p.grad hs α0 inw B
  obtain ⟨c', G⟩ := good_space γ0 p.smooth p.grad hs α0 inw
  have Q := GrowTheorem.prd_space one_pos p.smooth p.grad hs α0 inw
  refine ⟨h₁, h10, O, fun f ν hf hν => ?_⟩
  obtain ⟨⟨φ, t, e⟩, b₀, o₀, A⟩ := F f hf
  obtain ⟨q, o, -⟩ := A φ t e
  obtain ⟨sX, sW, q1, q2⟩ := coef_in G B (p.smooth.add contDiff_const) (fun x w => by rw [fderiv_add_const, p.grad]) hs.smooth t
  rw [tilt_const] at q1 q2
  -- the mean of an inner product with the velocity gradient
  have k : ∀ Y : E × E → E, SC (fun z : E × E => ‖z‖ ^ 2) Y →
      |∫ z, ⟪gv φ z, Y z⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E)| ≤
        ∫ z, ν (Y z) ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := fun Y hY => by
    obtain ⟨C, C0, hC⟩ := semi_bound ν
    have i1 := Q.int _ (SC_inner quadN.nonneg (SC_gv quadN.nonneg t.1) hY)
    have i2 : Integrable (fun z => ν (Y z)) ((volume.tilted fun x => -U x).prod (stdGaussian E)) := by
      have i3 := Q.int _ (SC_normsq quadN.nonneg hY)
      have := Q.prob
      refine ((i3.add (integrable_const (1 : ℝ))).const_mul C).mono' ((semi_cont ν).comp hY.1.continuous).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg ν _)]
      refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ C0)
      change ‖Y z‖ ≤ ‖Y z‖ ^ 2 + 1
      nlinarith [sq_nonneg (‖Y z‖ - 1)]
    refine (abs_integral_le_integral_abs).trans (integral_mono i1.abs i2 fun z => ?_)
    exact hν φ _ t e z (Y z)
  refine ⟨b₀, _, o₀, o, sX, sW, ⟨φ, t, e⟩, ?_, ?_⟩
  · rw [sub_sub_cancel_left, abs_neg, q1]; exact k _ sX
  · rw [q, ← neg_add', abs_neg, q2]; exact k _ sW

end space

end RTS.BlkGrad
