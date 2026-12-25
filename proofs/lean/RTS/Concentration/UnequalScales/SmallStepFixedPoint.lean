import Mathlib

/-!
# Fixed points of maps that move a point by a small step

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. One step of the sampler changes its second moments `z` by `h G(h, z)`, where `h` is the size of the step. For small `h` such a map is
close to one step of the Euler method for the differential equation `z' = G(0, z)`.

`small_steps`: if `z₀` is a rest point of this equation and if a quadratic form decreases along the linearized equation, then for every
small `h` the iterates that start at `z₀` converge to a fixed point of the map. The fixed point is at a distance of the order `h` from `z₀`, and the
iterates approach it at the rate `exp (-q h n)`.
-/

open Filter Topology Set

namespace RTS.UnequalScales

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A number whose square is at most `m`-times smaller than a bound. -/
theorem le_of_form {m x R : ℝ} (m0 : 0 < m) (hR : 0 ≤ R) (h : m * x ^ 2 ≤ m * R ^ 2) : x ≤ R :=
  (abs_le.mp (abs_le_of_sq_le_sq (le_of_mul_le_mul_left h m0) hR)).2

/-- **Fixed points of maps with small steps.** For `(h, z)` in a neighborhood `U` of `(0, z₀)` with `h > 0` and `z` in the closed set `A`, the map is
`F h z = z + h G(h, z)`, and it does not leave `A`. The function `G` is strictly differentiable at `(0, z₀)` and vanishes there. The quadratic form `B` is
positive, and it decreases along the linearized equation, on differences of points of `A`. Then for all small `h` the iterates from `z₀` stay in `U` and
converge to a fixed point, with a rate that is proportional to `h`. -/
theorem small_steps [CompleteSpace M] {F : ℝ → M → M} {G : ℝ × M → M} {G' : ℝ × M →L[ℝ] M} {z₀ : M} {A : Set M} {U : Set (ℝ × M)}
    {B : M →L[ℝ] M →L[ℝ] ℝ} {m c : ℝ} (hG : HasStrictFDerivAt G G' (0, z₀)) (zero : G (0, z₀) = 0) (cl : IsClosed A) (mem : z₀ ∈ A)
    (hU : U ∈ 𝓝 ((0 : ℝ), z₀)) (hF : ∀ h z, 0 < h → (h, z) ∈ U → z ∈ A → F h z = z + h • G (h, z) ∧ F h z ∈ A)
    (symm : ∀ x y, B x y = B y x) (m0 : 0 < m) (pos : ∀ w, m * ‖w‖ ^ 2 ≤ B w w) (c0 : 0 < c)
    (diss : ∀ z ∈ A, ∀ z' ∈ A, B (z - z') (G' (0, z - z')) ≤ -(c * ‖z - z'‖ ^ 2)) :
    ∃ h₀ C q : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ 0 < q ∧ ∀ h, 0 < h → h ≤ h₀ → (∀ n : ℕ, (h, (F h)^[n] z₀) ∈ U ∧ (F h)^[n] z₀ ∈ A) ∧
      ∃ zs ∈ A, (h, zs) ∈ U ∧ F h zs = zs ∧ ‖zs - z₀‖ ≤ C * h ∧
        ∀ n : ℕ, ‖(F h)^[n] z₀ - zs‖ ≤ C * h * Real.exp (-(q * h * n)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ‖B‖ + 1 := ⟨_, rfl⟩
  have N1 : 1 ≤ N := by rw [hN]; linarith [norm_nonneg B]
  have N0 : 0 < N := by linarith
  have bB : ∀ x y, B x y ≤ N * ‖x‖ * ‖y‖ := fun x y => by
    refine (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ x y)).trans ?_)
    rw [hN]; gcongr; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = ‖G'‖ + 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; linarith [norm_nonneg G']
  have K0 : 0 < K := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (c / (2 * N)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have εc : N * ε ≤ c / 2 := by
    have : ε ≤ c / (2 * N) := by rw [hε]; exact min_le_right _ _
    calc N * ε ≤ N * (c / (2 * N)) := by gcongr
      _ = c / 2 := by field_simp
  -- `G` is close to its derivative in a neighborhood.
  obtain ⟨s, hs, ap⟩ := hG.approximates_deriv_on_nhds (c := ⟨ε, ε0.le⟩) (.inr ε0)
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hU)
  have inS : ∀ h z, 0 ≤ h → h ≤ r / 2 → ‖z - z₀‖ ≤ r / 2 → (h, z) ∈ s ∩ U := fun h z h0 h1 hz => hr (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm, Real.norm_of_nonneg h0]
    constructor <;> linarith)
  have lin : ∀ h z z', 0 ≤ h → h ≤ r / 2 → ‖z - z₀‖ ≤ r / 2 → ‖z' - z₀‖ ≤ r / 2 →
      ‖G (h, z) - G (h, z') - G' (0, z - z')‖ ≤ ε * ‖z - z'‖ := fun h z z' h0 h1 hz hz' => by
    have := ap (h, z) (inS h z h0 h1 hz).1 (h, z') (inS h z' h0 h1 hz').1
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact this
  have lip : ∀ h z z', 0 ≤ h → h ≤ r / 2 → ‖z - z₀‖ ≤ r / 2 → ‖z' - z₀‖ ≤ r / 2 → ‖G (h, z) - G (h, z')‖ ≤ K * ‖z - z'‖ :=
    fun h z z' h0 h1 hz hz' => by
      have l := lin h z z' h0 h1 hz hz'
      have b := G'.le_opNorm (0, z - z')
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at b
      have t := norm_add_le (G (h, z) - G (h, z') - G' (0, z - z')) (G' (0, z - z'))
      rw [sub_add_cancel] at t
      rw [hK]; nlinarith [norm_nonneg (z - z')]
  have base : ‖z₀ - z₀‖ ≤ r / 2 := by rw [sub_self, norm_zero]; linarith
  have at0 : ∀ h, 0 ≤ h → h ≤ r / 2 → ‖G (h, z₀)‖ ≤ K * h := fun h h0 h1 => by
    have l := ap (h, z₀) (inS h z₀ h0 h1 base).1 (0, z₀) (inS 0 z₀ le_rfl (by linarith) base).1
    rw [zero, sub_zero, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Real.norm_of_nonneg h0] at l
    have b := G'.le_opNorm (h, 0)
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Real.norm_of_nonneg h0] at b
    have t := norm_add_le (G (h, z₀) - G' (h, 0)) (G' (h, 0))
    rw [sub_add_cancel] at t
    have l' : ‖G (h, z₀) - G' (h, 0)‖ ≤ ε * h := l
    rw [hK]; nlinarith
  -- One step contracts the quadratic form.
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c / (2 * N) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have contr : ∀ h, 0 < h → h ≤ r / 2 → h * (N * K ^ 2) ≤ c / 2 → ∀ z ∈ A, ∀ z' ∈ A, ‖z - z₀‖ ≤ r / 2 → ‖z' - z₀‖ ≤ r / 2 →
      B (F h z - F h z') (F h z - F h z') ≤ (1 - κ * h) * B (z - z') (z - z') := by
    intro h h0 h1 h2 z hz z' hz' bz bz'
    obtain ⟨d, hd⟩ : ∃ d, d = z - z' := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = G (h, z) - G (h, z') := ⟨_, rfl⟩
    have e : F h z - F h z' = d + h • u := by
      rw [(hF h z h0 (inS h z h0.le h1 bz).2 hz).1, (hF h z' h0 (inS h z' h0.le h1 bz').2 hz').1, hu, hd, smul_sub]; abel
    have l := lin h z z' h0.le h1 bz bz'
    have nu := lip h z z' h0.le h1 bz bz'
    have a1 := diss z hz z' hz'
    rw [← hu, ← hd] at l
    rw [← hu, ← hd] at nu
    rw [← hd] at a1 ⊢
    have d0 := norm_nonneg d
    have b1 : B d u ≤ -(c / 2 * ‖d‖ ^ 2) := by
      have a2 := bB d (u - G' (0, d))
      have a3 : B d u = B d (G' (0, d)) + B d (u - G' (0, d)) := by rw [map_sub]; ring
      have a4 : N * ‖d‖ * ‖u - G' (0, d)‖ ≤ c / 2 * ‖d‖ ^ 2 := by
        calc _ ≤ N * ‖d‖ * (ε * ‖d‖) := by gcongr
          _ = N * ε * ‖d‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      rw [a3]; linarith
    have b2 : B u u ≤ N * K ^ 2 * ‖d‖ ^ 2 := by
      calc _ ≤ N * ‖u‖ * ‖u‖ := bB u u
        _ ≤ N * (K * ‖d‖) * (K * ‖d‖) := by gcongr
        _ = _ := by ring
    have b3 : κ * B d d ≤ c / 2 * ‖d‖ ^ 2 := by
      calc _ ≤ κ * (N * ‖d‖ * ‖d‖) := by gcongr; exact bB d d
        _ = _ := by rw [hκ]; field_simp
    have e2 : B (d + h • u) (d + h • u) = B d d + 2 * h * B d u + h ^ 2 * B u u := by
      have := symm u d
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [this]; ring
    have s1 : h * (h * (N * K ^ 2)) * ‖d‖ ^ 2 ≤ h * (c / 2) * ‖d‖ ^ 2 := by gcongr
    have t1 := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ 2 * h)
    have t2 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ h ^ 2)
    have t3 := mul_le_mul_of_nonneg_left b3 h0.le
    rw [e, e2]; linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = m * (r / 2) ^ 2 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have near : ∀ w : M, B w w ≤ ρ → ‖w‖ ≤ r / 2 := fun w hw => le_of_form m0 (by linarith) (((pos w).trans hw).trans hρ.le)
  obtain ⟨R, hR⟩ : ∃ R, R = √(N / m) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have R2 : m * R ^ 2 = N := by rw [hR, Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨min (r / 2) (min (c / (2 * (N * K ^ 2))) (min 1 (min (1 / κ) (κ * ρ / (N * r * K + N * K ^ 2))))), 2 * R * K / κ, κ / 2, by positivity,
    by positivity, by positivity, fun h h0 hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨g1, g2, g3, g4, g5⟩ := hh
  rw [le_div_iff₀ (by positivity)] at g2 g4 g5
  have g2' : h * (N * K ^ 2) ≤ c / 2 := by linarith
  have w0 : 0 ≤ 1 - κ * h := by linarith
  have ez : ‖h • G (h, z₀)‖ ≤ K * h ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg h0.le]; nlinarith [at0 h h0.le g1]
  -- A ball around `z₀` is mapped into itself.
  have stay : ∀ z ∈ A, B (z - z₀) (z - z₀) ≤ ρ → F h z ∈ A ∧ B (F h z - z₀) (F h z - z₀) ≤ ρ := by
    intro z hz bz
    have nz := near _ bz
    refine ⟨(hF h z h0 (inS h z h0.le g1 nz).2 hz).2, ?_⟩
    have c1 := contr h h0 g1 g2' z hz z₀ mem nz base
    obtain ⟨w, hw⟩ : ∃ w, w = F h z - F h z₀ := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = h • G (h, z₀) := ⟨_, rfl⟩
    have e1 : F h z - z₀ = w + e := by
      rw [hw, he, (hF h z₀ h0 (inS h z₀ h0.le g1 base).2 mem).1]; abel
    rw [← hw] at c1
    rw [← he] at ez
    have bw : B w w ≤ (1 - κ * h) * ρ := c1.trans (mul_le_mul_of_nonneg_left bz w0)
    have nw : ‖w‖ ≤ r / 2 := near w (bw.trans (by nlinarith [mul_pos κ0 h0]))
    have e2 : B (w + e) (w + e) = B w w + 2 * B w e + B e e := by
      have := symm e w
      simp only [map_add, add_apply]
      rw [this]; ring
    have a1 : B w e ≤ N * (r / 2) * (K * h ^ 2) := (bB w e).trans (by gcongr)
    have a2 : B e e ≤ N * K ^ 2 * h ^ 2 := by
      calc _ ≤ N * ‖e‖ * ‖e‖ := bB e e
        _ ≤ N * (K * h ^ 2) * (K * h ^ 2) := by gcongr
        _ = N * K ^ 2 * h ^ 2 * h ^ 2 := by ring
        _ ≤ N * K ^ 2 * h ^ 2 * 1 := by gcongr; nlinarith
        _ = _ := by ring
    have a3 := mul_le_mul_of_nonneg_left g5 h0.le
    rw [e1, e2]; linarith
  have orb : ∀ n : ℕ, (F h)^[n] z₀ ∈ A ∧ B ((F h)^[n] z₀ - z₀) ((F h)^[n] z₀ - z₀) ≤ ρ := fun n => by
    induction n with
    | zero => exact ⟨mem, by simp [ρ0.le]⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact stay _ ih.1 ih.2
  have orbU : ∀ n : ℕ, (h, (F h)^[n] z₀) ∈ U := fun n => (inS h _ h0.le g1 (near _ (orb n).2)).2
  -- The distances of successive iterates decrease geometrically.
  have dec : ∀ n : ℕ, B ((F h)^[n + 1] z₀ - (F h)^[n] z₀) ((F h)^[n + 1] z₀ - (F h)^[n] z₀) ≤ (1 - κ * h) ^ n * (N * (K * h ^ 2) ^ 2) := fun n => by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, zero_add, Function.iterate_one, Function.iterate_zero, id, (hF h z₀ h0 (inS h z₀ h0.le g1 base).2 mem).1,
        add_sub_cancel_left]
      calc _ ≤ N * ‖h • G (h, z₀)‖ * ‖h • G (h, z₀)‖ := bB _ _
        _ ≤ N * (K * h ^ 2) * (K * h ^ 2) := by gcongr
        _ = _ := by ring
    | succ n ih =>
      have k := contr h h0 g1 g2' _ (orb (n + 1)).1 _ (orb n).1 (near _ (orb (n + 1)).2) (near _ (orb n).2)
      rw [← Function.iterate_succ_apply' (F h) (n + 1), ← Function.iterate_succ_apply' (F h) n] at k
      refine k.trans ((mul_le_mul_of_nonneg_left ih w0).trans (le_of_eq ?_))
      ring
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = √(1 - κ * h) := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θ2 : θ ^ 2 = 1 - κ * h := by rw [hθ, Real.sq_sqrt w0]
  have θ1 : θ ≤ 1 - κ / 2 * h := by
    rw [hθ, Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (κ * h)]
  have pq : 0 < κ / 2 * h := by positivity
  have geo : ∀ n : ℕ, dist ((F h)^[n] z₀) ((F h)^[n + 1] z₀) ≤ R * (K * h ^ 2) * θ ^ n := fun n => by
    rw [dist_comm, dist_eq_norm]
    refine le_of_form m0 (by positivity) (((pos _).trans (dec n)).trans (le_of_eq ?_))
    rw [← θ2, ← R2]; ring
  have θlt : θ < 1 := by linarith
  obtain ⟨zs, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ _ θlt geo)
  have zsA : zs ∈ A := cl.mem_of_tendsto lim (.of_forall fun n => (orb n).1)
  have zsB : B (zs - z₀) (zs - z₀) ≤ ρ := by
    have cB : Continuous fun z : M => B (z - z₀) (z - z₀) := by fun_prop
    exact le_of_tendsto' ((cB.tendsto zs).comp lim) fun n => (orb n).2
  have nzs := near _ zsB
  have rate : ∀ n : ℕ, ‖(F h)^[n] z₀ - zs‖ ≤ 2 * R * K / κ * h * Real.exp (-(κ / 2 * h * n)) := fun n => by
    have k := dist_le_of_le_geometric_of_tendsto θ _ θlt geo lim n
    rw [dist_eq_norm] at k
    have ex : θ ^ n ≤ Real.exp (-(κ / 2 * h * n)) := by
      have : θ ≤ Real.exp (-(κ / 2 * h)) := θ1.trans (by linarith [Real.add_one_le_exp (-(κ / 2 * h))])
      calc θ ^ n ≤ Real.exp (-(κ / 2 * h)) ^ n := by gcongr
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    refine k.trans ?_
    rw [div_le_iff₀ (by linarith)]
    calc R * (K * h ^ 2) * θ ^ n ≤ R * (K * h ^ 2) * Real.exp (-(κ / 2 * h * n)) := by gcongr
      _ = 2 * R * K / κ * h * Real.exp (-(κ / 2 * h * n)) * (κ / 2 * h) := by field_simp
      _ ≤ _ := by gcongr; linarith
  refine ⟨fun n => ⟨orbU n, (orb n).1⟩, zs, zsA, (inS h zs h0.le g1 nzs).2, ?_, ?_, rate⟩
  · -- The limit is a fixed point.
    have t1 : Tendsto (fun n : ℕ => (F h)^[n + 1] z₀) atTop (𝓝 zs) := lim.comp (tendsto_add_atTop_nat 1)
    have t2 : Tendsto (fun n : ℕ => (F h)^[n + 1] z₀) atTop (𝓝 (F h zs)) := by
      have g : Tendsto (fun n : ℕ => G (h, (F h)^[n] z₀)) atTop (𝓝 (G (h, zs))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => lip h _ _ h0.le g1 (near _ (orb n).2) nzs) ?_
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp lim).const_mul K
      have := lim.add (g.const_smul h)
      rw [← (hF h zs h0 (inS h zs h0.le g1 nzs).2 zsA).1] at this
      refine this.congr fun n => ?_
      rw [Function.iterate_succ_apply', (hF h _ h0 (orbU n) (orb n).1).1]
    exact tendsto_nhds_unique t2 t1
  · have := rate 0
    rw [Function.iterate_zero, id, norm_sub_rev] at this
    simpa using this

end RTS.UnequalScales
