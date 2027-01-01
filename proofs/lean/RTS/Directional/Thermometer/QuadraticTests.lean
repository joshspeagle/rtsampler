import RTS.Basics.Gaussian.ReferenceSamplerLaws

/-!
# Quadratic test functions for the stationary law of a diffusion (for `ScalarThermostats`)

The diffusion is `dz = G(z) dt + ∑ √(2 B_i) β_i dW_i` with constant vectors `β_i`. Here a law is called stationary if the mean
of the generator vanishes for every smooth test function with compact support. Every stationary law of the process has this property.

* `quadratic`: if the drift grows at most quadratically and the law has third moments, the mean of the generator also vanishes for the products of two
  linear functions.
-/

open MeasureTheory Measure Filter Topology Real
open scoped ContDiff

namespace RTS.QuadraticTests

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]

/-- The generator of `dz = G(z) dt + ∑ √(2 B_i) β_i dW_i`. -/
noncomputable def generator (G : V → V) (β : ι → V) (B : ι → ℝ) (f : V → ℝ) (z : V) : ℝ :=
  fderiv ℝ f z (G z) + ∑ i, B i * fderiv ℝ (fun y => fderiv ℝ f y (β i)) z (β i)

/-- A stationary law: the mean of the generator vanishes for every smooth test function with compact support. Every stationary law of the process satisfies
this. The converse is not proved here. -/
def Stationary [MeasurableSpace V] (G : V → V) (β : ι → V) (B : ι → ℝ) (μ : Measure V) : Prop :=
  ∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ z, generator G β B f z ∂μ = 0

/-- The generator of a product `χ(c z) l(z) l'(z)` with two linear functions. -/
theorem generator_cut {χ : V → ℝ} (sχ : ContDiff ℝ ∞ χ) (G : V → V) (β : ι → V) (B : ι → ℝ) (l l' : V →L[ℝ] ℝ) (c : ℝ) (z : V) :
    generator G β B (fun z => χ (c • z) * (l z * l' z)) z =
      χ (c • z) * (l z * l' (G z) + l (G z) * l' z + ∑ i, B i * (2 * (l (β i) * l' (β i)))) +
      c * (l z * l' z * fderiv ℝ χ (c • z) (G z) + ∑ i, B i * (2 * (l z * l' (β i) + l (β i) * l' z) * fderiv ℝ χ (c • z) (β i))) +
      c ^ 2 * (l z * l' z * ∑ i, B i * fderiv ℝ (fun y => fderiv ℝ χ y (β i)) (c • z) (β i)) := by
  have scale : ∀ {g : V → ℝ}, Differentiable ℝ g → ∀ z, HasFDerivAt (fun z : V => g (c • z)) (c • fderiv ℝ g (c • z)) z :=
    fun {g} hg z => by
      have h2 := (hg (c • z)).hasFDerivAt.comp z ((ContinuousLinearMap.id ℝ V).hasFDerivAt.const_smul c)
      exact h2.congr_fderiv (by ext v; simp)
  have dχ : Differentiable ℝ χ := sχ.differentiable (by simp)
  have first : ∀ z v, fderiv ℝ (fun z => χ (c • z) * (l z * l' z)) z v =
      χ (c • z) * (l z * l' v + l v * l' z) + l z * l' z * (c * fderiv ℝ χ (c • z) v) := fun z v => by
    refine (DFunLike.congr_fun ((scale dχ z).mul (l.hasFDerivAt.mul l'.hasFDerivAt)).fderiv v).trans ?_
    simp; ring
  have second : ∀ v, fderiv ℝ (fun y => fderiv ℝ (fun z => χ (c • z) * (l z * l' z)) y v) z v =
      χ (c • z) * (2 * (l v * l' v)) + c * (2 * (l z * l' v + l v * l' z) * fderiv ℝ χ (c • z) v) +
        c ^ 2 * (l z * l' z * fderiv ℝ (fun y => fderiv ℝ χ y v) (c • z) v) := fun v => by
    simp only [first]
    have d2 : Differentiable ℝ fun y => fderiv ℝ χ y v :=
      ((sχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
    have h1 := (scale dχ z).mul ((l.hasFDerivAt (x := z)).mul_const (l' v) |>.add ((l'.hasFDerivAt (x := z)).const_mul (l v)))
    have h2 := ((l.hasFDerivAt (x := z)).mul (l'.hasFDerivAt (x := z))).mul ((scale d2 z).const_mul c)
    refine (DFunLike.congr_fun (h1.add h2).fderiv v).trans ?_
    simp; ring
  rw [generator, first]
  simp only [second]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (B _)]
  ring

theorem continuous_second {χ : V → ℝ} (sχ : ContDiff ℝ ∞ χ) (v : V) : Continuous fun w => fderiv ℝ (fun y => fderiv ℝ χ y v) w v :=
  (((sχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv (by simp)).clm_apply continuous_const

/-- The generator of the cut-off test function is continuous in the scale `c` and the state together. -/
theorem continuous_cut {χ : V → ℝ} (sχ : ContDiff ℝ ∞ χ) {G : V → V} (kG : Continuous G) (β : ι → V) (B : ι → ℝ) (l l' : V →L[ℝ] ℝ) :
    Continuous fun q : ℝ × V => generator G β B (fun z => χ (q.1 • z) * (l z * l' z)) q.2 := by
  have m : Continuous fun q : ℝ × V => q.1 • q.2 := continuous_fst.smul continuous_snd
  have k0 : Continuous fun q : ℝ × V => χ (q.1 • q.2) := sχ.continuous.comp m
  have k1 : Continuous fun q : ℝ × V => fderiv ℝ χ (q.1 • q.2) := (sχ.continuous_fderiv (by simp)).comp m
  have k2 : ∀ v, Continuous fun q : ℝ × V => fderiv ℝ (fun y => fderiv ℝ χ y v) (q.1 • q.2) v := fun v => (continuous_second sχ v).comp m
  have kg : Continuous fun q : ℝ × V => G q.2 := kG.comp continuous_snd
  have k3 : Continuous fun q : ℝ × V => fderiv ℝ χ (q.1 • q.2) (G q.2) := k1.clm_apply kg
  have k4 : ∀ v, Continuous fun q : ℝ × V => fderiv ℝ χ (q.1 • q.2) v := fun v => k1.clm_apply continuous_const
  have k5 : ∀ L : V →L[ℝ] ℝ, Continuous fun q : ℝ × V => L q.2 := fun L => L.continuous.comp continuous_snd
  have k6 : ∀ L : V →L[ℝ] ℝ, Continuous fun q : ℝ × V => L (G q.2) := fun L => L.continuous.comp kg
  simp only [generator_cut sχ G β B l l']
  generalize hd : fderiv ℝ χ = d at *
  exact ((k0.mul ((((k5 l).mul (k6 l')).add ((k6 l).mul (k5 l'))).add continuous_const)).add (continuous_fst.mul
    ((((k5 l).mul (k5 l')).mul k3).add (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_const.mul
      (((k5 l).mul continuous_const).add (continuous_const.mul (k5 l')))).mul (k4 (β i))))))).add
    ((continuous_fst.pow 2).mul (((k5 l).mul (k5 l')).mul (continuous_finsetSum _ fun i _ => continuous_const.mul (k2 (β i)))))

/-- One bound for all cut-off functions. -/
theorem cut_bound {χ : V → ℝ} (sχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) (b1 : ∀ z, |χ z| ≤ 1) {G : V → V} {K : ℝ}
    (hG : ∀ z, ‖G z‖ ≤ K * (1 + ‖z‖) ^ 2) (β : ι → V) (B : ι → ℝ) (l l' : V →L[ℝ] ℝ) :
    ∃ T, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ z, ‖generator G β B (fun z => χ (c • z) * (l z * l' z)) z‖ ≤ T * (1 + ‖z‖) ^ 3 := by
  have k1 : Continuous (fderiv ℝ χ) := sχ.continuous_fderiv (by simp)
  -- the derivatives of the cut-off function are bounded, also with the weight `|w|`
  obtain ⟨M, hM⟩ := (cχ.fderiv ℝ).exists_bound_of_continuous k1
  obtain ⟨M₁, hM₁⟩ := ((cχ.fderiv ℝ).smul_left (f := fun w : V => ‖w‖)).exists_bound_of_continuous (continuous_norm.smul k1)
  have M₂ : ∀ i, ∃ C, ∀ w, ‖fderiv ℝ (fun y => fderiv ℝ χ y (β i)) w (β i)‖ ≤ C := fun i =>
    ((cχ.fderiv_apply ℝ (β i)).fderiv_apply ℝ (β i)).exists_bound_of_continuous (continuous_second sχ (β i))
  choose M₂ hM₂ using M₂
  refine ⟨(‖l‖ * ‖l'‖ * K + ‖l‖ * ‖l'‖ * K + ∑ i, |B i| * (2 * |l (β i) * l' (β i)|)) +
    (‖l‖ * ‖l'‖ * M₁ * K + ∑ i, |B i| * (2 * (‖l‖ * |l' (β i)| + |l (β i)| * ‖l'‖) * (M * ‖β i‖))) + ‖l‖ * ‖l'‖ * ∑ i, |B i| * M₂ i, fun c c0 c1 z => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1 + ‖z‖ := ⟨_, rfl⟩
  have r1 : 1 ≤ r := by rw [hr]; linarith [norm_nonneg z]
  have r0 : 0 ≤ r := by linarith
  have K0 : 0 ≤ K := by have := (norm_nonneg _).trans (hG 0); simpa using this
  have zr : ‖z‖ ≤ r := by rw [hr]; linarith
  have hl : |l z| ≤ ‖l‖ * r := (l.le_opNorm z).trans (by gcongr)
  have hl' : |l' z| ≤ ‖l'‖ * r := (l'.le_opNorm z).trans (by gcongr)
  have gz : ‖G z‖ ≤ K * r ^ 2 := by rw [hr]; exact hG z
  have hg : |l (G z)| ≤ ‖l‖ * (K * r ^ 2) := (l.le_opNorm _).trans (by gcongr)
  have hg' : |l' (G z)| ≤ ‖l'‖ * (K * r ^ 2) := (l'.le_opNorm _).trans (by gcongr)
  have r3 : 1 ≤ r ^ 3 := one_le_pow₀ r1
  have r13 : r ≤ r ^ 3 := le_self_pow₀ r1 (by norm_num)
  have r23 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ r1 (by norm_num)
  have weight : c * ‖z‖ * ‖fderiv ℝ χ (c • z)‖ ≤ M₁ := by
    have : ‖‖c • z‖ • fderiv ℝ χ (c • z)‖ ≤ M₁ := hM₁ (c • z)
    rwa [norm_smul, norm_norm, norm_smul, norm_eq_abs, abs_of_nonneg c0] at this
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have sum : ∀ {y Y : ι → ℝ}, (∀ i, |y i| ≤ Y i) → |∑ i, B i * y i| ≤ ∑ i, |B i| * Y i := fun {y Y} H =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (H i) (abs_nonneg _))
  obtain ⟨A, hA⟩ : ∃ A, A = l z * l' (G z) + l (G z) * l' z + ∑ i, B i * (2 * (l (β i) * l' (β i))) := ⟨_, rfl⟩
  have t1 : |χ (c • z) * A| ≤
      (‖l‖ * ‖l'‖ * K + ‖l‖ * ‖l'‖ * K + ∑ i, |B i| * (2 * |l (β i) * l' (β i)|)) * r ^ 3 := by
    have h := sum fun i => (le_of_eq (by rw [abs_mul, abs_two]) : |2 * (l (β i) * l' (β i))| ≤ 2 * |l (β i) * l' (β i)|)
    have p := (abs_nonneg _).trans h
    rw [abs_mul]
    calc |χ (c • z)| * |A| ≤ 1 * |A| := by gcongr; exact b1 _
      _ ≤ |l z| * |l' (G z)| + |l (G z)| * |l' z| + |∑ i, B i * (2 * (l (β i) * l' (β i)))| := by
          rw [one_mul, ← abs_mul, ← abs_mul, hA]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ‖l‖ * r * (‖l'‖ * (K * r ^ 2)) + ‖l‖ * (K * r ^ 2) * (‖l'‖ * r) + (∑ i, |B i| * (2 * |l (β i) * l' (β i)|)) * r ^ 3 := by
          refine add_le_add (add_le_add (by gcongr) (by gcongr)) (h.trans (le_mul_of_one_le_right p r3))
      _ = _ := by ring
  have t2 : |c * (l z * l' z * fderiv ℝ χ (c • z) (G z) + ∑ i, B i * (2 * (l z * l' (β i) + l (β i) * l' z) * fderiv ℝ χ (c • z) (β i)))| ≤
      (‖l‖ * ‖l'‖ * M₁ * K + ∑ i, |B i| * (2 * (‖l‖ * |l' (β i)| + |l (β i)| * ‖l'‖) * (M * ‖β i‖))) * r ^ 3 := by
    have h : ∀ i, |2 * (l z * l' (β i) + l (β i) * l' z) * fderiv ℝ χ (c • z) (β i)| ≤
        2 * (‖l‖ * |l' (β i)| + |l (β i)| * ‖l'‖) * (M * ‖β i‖) * r := fun i => by
      have h1 : |l z * l' (β i) + l (β i) * l' z| ≤ ‖l‖ * r * |l' (β i)| + |l (β i)| * (‖l'‖ * r) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]; gcongr
      have h2 : |fderiv ℝ χ (c • z) (β i)| ≤ M * ‖β i‖ := ((fderiv ℝ χ (c • z)).le_opNorm _).trans (by gcongr; exact hM _)
      rw [abs_mul, abs_mul, abs_two]
      calc _ ≤ 2 * (‖l‖ * r * |l' (β i)| + |l (β i)| * (‖l'‖ * r)) * (M * ‖β i‖) := by gcongr
        _ = _ := by ring
    have p : 0 ≤ ∑ i, |B i| * (2 * (‖l‖ * |l' (β i)| + |l (β i)| * ‖l'‖) * (M * ‖β i‖)) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h0 : |c * (l z * l' z * fderiv ℝ χ (c • z) (G z))| ≤ ‖l‖ * ‖l'‖ * M₁ * K * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg c0]
      calc c * (|l z| * |l' z| * |fderiv ℝ χ (c • z) (G z)|) ≤ c * (‖l‖ * ‖z‖ * (‖l'‖ * r) * (‖fderiv ℝ χ (c • z)‖ * (K * r ^ 2))) := by
            have a1 : |l z| ≤ ‖l‖ * ‖z‖ := l.le_opNorm z
            have a2 : |fderiv ℝ χ (c • z) (G z)| ≤ ‖fderiv ℝ χ (c • z)‖ * (K * r ^ 2) :=
              ((fderiv ℝ χ (c • z)).le_opNorm (G z)).trans (by gcongr)
            gcongr
        _ = (c * ‖z‖ * ‖fderiv ℝ χ (c • z)‖) * (‖l‖ * ‖l'‖ * K * r ^ 3) := by ring
        _ ≤ M₁ * (‖l‖ * ‖l'‖ * K * r ^ 3) := by gcongr
        _ = _ := by ring
    have h1 : |c * ∑ i, B i * (2 * (l z * l' (β i) + l (β i) * l' z) * fderiv ℝ χ (c • z) (β i))| ≤
        (∑ i, |B i| * (2 * (‖l‖ * |l' (β i)| + |l (β i)| * ‖l'‖) * (M * ‖β i‖))) * r ^ 3 := by
      rw [abs_mul, abs_of_nonneg c0]
      refine (mul_le_of_le_one_left (abs_nonneg _) c1).trans ((sum h).trans ?_)
      rw [show ∑ i, |B i| * (2 * (‖l‖ * |l' (β i)| + |l (β i)| * ‖l'‖) * (M * ‖β i‖) * r) =
        (∑ i, |B i| * (2 * (‖l‖ * |l' (β i)| + |l (β i)| * ‖l'‖) * (M * ‖β i‖))) * r by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring]
      exact mul_le_mul_of_nonneg_left r13 p
    rw [mul_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h0 h1)
  have t3 : |c ^ 2 * (l z * l' z * ∑ i, B i * fderiv ℝ (fun y => fderiv ℝ χ y (β i)) (c • z) (β i))| ≤
      ‖l‖ * ‖l'‖ * (∑ i, |B i| * M₂ i) * r ^ 3 := by
    have h := sum fun i => hM₂ i (c • z)
    have p := (abs_nonneg _).trans h
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c)]
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ c0 c1)).trans ?_
    calc _ ≤ ‖l‖ * r * (‖l'‖ * r) * ∑ i, |B i| * M₂ i := by gcongr
      _ = ‖l‖ * ‖l'‖ * (∑ i, |B i| * M₂ i) * r ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [generator_cut sχ, norm_eq_abs, ← hr, ← hA]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  calc _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **The test functions can be products of two linear functions**, if the drift grows at most quadratically and the law has third moments. -/
theorem quadratic {G : V → V} (kG : Continuous G) {K : ℝ} (hG : ∀ z, ‖G z‖ ≤ K * (1 + ‖z‖) ^ 2) {β : ι → V} {B : ι → ℝ} {μ : Measure V}
    [IsProbabilityMeasure μ] (hs : Stationary G β B μ) (h3 : Integrable (fun z => ‖z‖ ^ 3) μ) (l l' : V →L[ℝ] ℝ) :
    ∫ z, (l z * l' (G z) + l (G z) * l' z + ∑ i, B i * (2 * (l (β i) * l' (β i)))) ∂μ = 0 := by
  obtain ⟨χ, sχ, cχ, one, b1⟩ : ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, ‖z‖ ≤ 1 → χ z = 1) ∧ ∀ z, |χ z| ≤ 1 := by
    let χ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
    exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun z hz => χ.one_of_mem_closedBall (by simpa using hz),
      fun z => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one⟩
  obtain ⟨T, dom⟩ := cut_bound sχ cχ b1 hG β B l l'
  let A : V → ℝ := fun z => l z * l' (G z) + l (G z) * l' z + ∑ i, B i * (2 * (l (β i) * l' (β i)))
  obtain ⟨F, hF⟩ : ∃ F : ℝ → V → ℝ, F = fun c => generator G β B fun z => χ (c • z) * (l z * l' z) := ⟨_, rfl⟩
  have kF : Continuous fun q : ℝ × V => F q.1 q.2 := by rw [hF]; exact continuous_cut sχ kG β B l l'
  replace dom : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ z, ‖F c z‖ ≤ T * (1 + ‖z‖) ^ 3 := by rw [hF]; exact dom
  have iT : Integrable (fun z : V => T * (1 + ‖z‖) ^ 3) μ := by
    refine (((integrable_const (4 : ℝ)).add (h3.const_mul 4)).mono' (by fun_prop) (.of_forall fun z => ?_)).const_mul T
    have := norm_nonneg z
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    change (1 + ‖z‖) ^ 3 ≤ 4 + 4 * ‖z‖ ^ 3
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + ‖z‖) (sq_nonneg (1 - ‖z‖))]
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have cp : ∀ n, 0 < c n := fun n => Nat.one_div_pos_of_nat
  have cl : ∀ n, c n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have kz : ∀ c : ℝ, Continuous (F c) := fun c => by
    have m : Continuous fun z : V => (c, z) := by fun_prop
    exact kF.comp m
  have lim : Tendsto (fun n => ∫ z, F (c n) z ∂μ) atTop (𝓝 (∫ z, A z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (kz (c n)).aestronglyMeasurable) iT
      (fun n => .of_forall (dom _ (cp n).le (cl n))) (.of_forall fun z => ?_)
    have k : Continuous fun c : ℝ => F c z := by
      have m : Continuous fun c : ℝ => (c, z) := by fun_prop
      exact kF.comp m
    have h := (k.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : F 0 z = A z := by
      rw [hF]
      change generator G β B _ z = _
      rw [generator_cut sχ, zero_smul, one 0 (by simp)]
      simp [A]
    rwa [h0] at h
  have zero : ∀ n, ∫ z, F (c n) z ∂μ = 0 := fun n => by
    rw [hF]; exact hs _ ((sχ.comp (contDiff_const_smul _)).mul (l.contDiff.mul l'.contDiff)) ((cχ.comp_smul (cp n).ne').mul_right)
  simp only [zero] at lim
  exact (tendsto_nhds_unique lim tendsto_const_nhds)

end RTS.QuadraticTests
