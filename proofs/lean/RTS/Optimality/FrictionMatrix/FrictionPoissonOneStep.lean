import RTS.Optimality.FrictionMatrix.FrictionPoissonExpectation
import RTS.Models.PoissonModels.SmoothLimits

/-!
# The Poisson equation for a friction matrix, part 5: one step against the generator (paper: `thm:friction-matrix`)

* `gen_error`: at a fixed state `z`, one step of size `1 / n` changes a smooth `ψ` on average by `genM s (fr Q) ψ z / n`, up to an error of
  relative size `1 / √n`. The constant depends on `z` and on the growth of the first three derivatives of `ψ`. The proof is Taylor's formula
  of order three with the first two moments of the noise. `trace` identifies the second moment `∑ D²ψ (Q eᵢ, Q eᵢ)` with the trace against
  the friction matrix `Q Qᵀ`.
* `genM_tends`: the generator is continuous along convergence of the derivatives.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripTaylor

open DerivNorm ChainGenerator FricDefs FripOp DuoMatrix
open CurveTaylor (dir)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {s : E → E} {Q : E → F →L[ℝ] E} {V : E × E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem dir2 {ψ : E × E → ℝ} (h : ContDiff ℝ ∞ ψ) (a c z : E × E) : dir a (dir c ψ) z = fderiv ℝ (fderiv ℝ ψ) z a c := by
  have d : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z) z :=
    ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt
  have e : HasFDerivAt (dir c ψ) ((ContinuousLinearMap.apply ℝ ℝ c) ∘L fderiv ℝ (fderiv ℝ ψ) z) z :=
    (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp z d
  rw [dir, e.fderiv]; rfl

/-- The trace of a bilinear form against `σ σᵀ`, computed in the noise space and in the state space. -/
theorem trace (B : E →L[ℝ] E →L[ℝ] ℝ) (σ : F →L[ℝ] E) :
    ∑ i, B (σ (stdOrthonormalBasis ℝ F i)) (σ (stdOrthonormalBasis ℝ F i)) =
      ∑ j, B (stdOrthonormalBasis ℝ E j) (σ (ContinuousLinearMap.adjoint σ (stdOrthonormalBasis ℝ E j))) := by
  let e := stdOrthonormalBasis ℝ F
  let b := stdOrthonormalBasis ℝ E
  have r : ∀ j, B (b j) (σ (ContinuousLinearMap.adjoint σ (b j))) = ∑ i, ⟪b j, σ (e i)⟫ * B (b j) (σ (e i)) := fun j => by
    have := congrArg (fun u => B (b j) (σ u)) (e.sum_repr' (ContinuousLinearMap.adjoint σ (b j)))
    simp only [_root_.map_sum, map_smul, smul_eq_mul] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have l : ∀ i, B (σ (e i)) (σ (e i)) = ∑ j, ⟪b j, σ (e i)⟫ * B (b j) (σ (e i)) := fun i => by
    have := congrArg (fun u => B u (σ (e i))) (b.sum_repr' (σ (e i)))
    simp only [_root_.map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul] at this
    exact this.symm
  change ∑ i, B (σ (e i)) (σ (e i)) = ∑ j, B (b j) (σ (ContinuousLinearMap.adjoint σ (b j)))
  simp only [r, l]
  exact sum_comm

/-- The generator is continuous along convergence of the derivatives, for every filter. -/
theorem genM_tends {ι : Type*} {l : Filter ι} (s : E → E) (G : E → E →L[ℝ] E) {f : ι → E × E → ℝ} {g : E × E → ℝ}
    (hf : ∀ᶠ n in l, ContDiff ℝ ∞ (f n)) (hg : ContDiff ℝ ∞ g) (z : E × E)
    (h : ∀ k, Tendsto (fun n => iteratedFDeriv ℝ k (f n) z) l (𝓝 (iteratedFDeriv ℝ k g z))) :
    Tendsto (fun n => genM s G (f n) z) l (𝓝 (genM s G g z)) := by
  have h1 : ∀ w, Tendsto (fun n => fderiv ℝ (f n) z w) l (𝓝 (fderiv ℝ g z w)) := fun w => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E × E) ℝ fun _ => w).continuous.tendsto _).comp (h 1)
    have e : ∀ f : E × E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E × E) ℝ fun _ => w)
        (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z w := fun f => by
      change iteratedFDeriv ℝ 1 f z (fun _ => w) = _
      rw [iteratedFDeriv_one_apply]
    simpa only [Function.comp_def, e] using this
  have h2 : ∀ w w', Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n)) z w w') l (𝓝 (fderiv ℝ (fderiv ℝ g) z w w')) := fun w w' => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × E) ℝ ![w, w']).continuous.tendsto _).comp (h 2)
    have e : ∀ f : E × E → ℝ, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E × E) ℝ ![w, w'])
        (iteratedFDeriv ℝ 2 f z) = fderiv ℝ (fderiv ℝ f) z w w' := fun f => by
      change iteratedFDeriv ℝ 2 f z ![w, w'] = _
      rw [iteratedFDeriv_two_apply]; rfl
    simpa only [Function.comp_def, e] using this
  simp only [genM, refM, dir2 hg]
  refine ((h1 _).add ((tendsto_finsetSum _ fun i _ => h2 _ _).sub (h1 _))).congr' ?_
  filter_upwards [hf] with n hn
  simp only [dir2 hn]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

set_option maxHeartbeats 1600000 in
/-- **One step against the generator** at a fixed state. -/
theorem gen_error (cs : Continuous s) (cQ : Continuous Q) {θ A L : ℝ} (θ0 : 0 ≤ θ) (A0 : 0 ≤ A) (z : E × E)
    (shift : ∀ w, V (z + w) ≤ L + A * ‖w‖ ^ 2) : ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ n ≥ N, ∀ (ψ : E × E → ℝ) (B : ℝ), ContDiff ℝ ∞ ψ →
      (∀ z, dn 3 ψ z ≤ B * exp (θ * V z)) → |n * (Op s Q (1 / n) ψ z - ψ z) - genM s (fr Q) ψ z| ≤ D * B * √(1 / n) := by
  obtain ⟨q, hq⟩ : ∃ q, q = ‖Q z.1‖ := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; exact norm_nonneg _
  obtain ⟨c, hc⟩ : ∃ c, c = 2 + √2 * q := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  let b : E := s z.1 - fr Q z.1 z.2
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + ‖z.2‖ + ‖b‖ := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by rw [hG]; linarith [norm_nonneg z.2, norm_nonneg b]
  have G0 : 0 ≤ G := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ F := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; exact Nat.cast_nonneg _
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ζ : F, exp (1 / 4 * ‖ζ‖ ^ 2) ∂stdGaussian F := ⟨_, rfl⟩
  have I0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun _ => (exp_pos _).le
  obtain ⟨T, hT⟩ : ∃ T, T = 6 * exp (1 / (2 * (1 / 8 : ℝ))) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = c ^ 3 * T * exp (θ * L + 1 / 4 * G ^ 2) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨P * I + (3 + 3 * d * q ^ 2) * (exp (θ * V z) * G ^ 2), ⌈16 * (θ * A * c ^ 2)⌉₊ + 1, by positivity, ?_⟩
  intro n hn ψ B hψ hB
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((dn_nonneg 3 ψ 0).trans (hB 0)) (exp_pos _)
  have nN : 16 * (θ * A * c ^ 2) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_pos _).trans_le hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / (n : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one n0]; exact n1
  have nh : n * h = 1 := by rw [hh]; field_simp
  have hsmall : θ * A * (2 * c ^ 2 * h) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right nN h0.le
    rw [nh] at this; linarith
  have hsq := sq_sqrt h0.le
  have hs0 : 0 < √h := sqrt_pos.mpr h0
  have hsh : h ≤ √h := by nlinarith [sqrt_le_one.mpr h1]
  -- the increment of one step
  let σ : F →L[ℝ] E := Q z.1
  have nσ : ∀ ζ, ‖σ ζ‖ ≤ q * ‖ζ‖ := fun ζ => by rw [hq]; exact (Q z.1).le_opNorm ζ
  let p : E × E := (h • z.2 + h ^ 2 • b, h • b)
  let J₀ : F →L[ℝ] E × E := (h • σ).prod σ
  let J : F →L[ℝ] E × E := √(2 * h) • J₀
  have hJ : ∀ ζ, J ζ = (√(2 * h) • h • σ ζ, √(2 * h) • σ ζ) := fun ζ => rfl
  have stpe : ∀ ζ, stQ s Q h z ζ = z + (p + J ζ) := by
    intro ζ
    rw [hJ]
    refine Prod.ext ?_ ?_
    · change z.1 + h • (z.2 + h • (s z.1 - fr Q z.1 z.2) + √(2 * h) • σ ζ) =
        z.1 + (h • z.2 + h ^ 2 • (s z.1 - fr Q z.1 z.2) + √(2 * h) • h • σ ζ)
      module
    · change z.2 + h • (s z.1 - fr Q z.1 z.2) + √(2 * h) • σ ζ =
        z.2 + (h • (s z.1 - fr Q z.1 z.2) + √(2 * h) • σ ζ)
      module
  have np : ‖p‖ ≤ 2 * h * G := by
    have x0 := norm_nonneg z.2
    have y0 := norm_nonneg b
    refine max_le ?_ ?_
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos (by positivity)]
      rw [hG]; nlinarith [mul_nonneg h0.le y0, mul_nonneg h0.le x0]
    · change ‖h • b‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0, hG]; nlinarith [mul_nonneg h0.le y0, mul_nonneg h0.le x0]
  have σe : √(2 * h) = √2 * √h := sqrt_mul (by positivity) h
  have nJ : ∀ ζ, ‖J ζ‖ ≤ √2 * √h * (q * ‖ζ‖) := fun ζ => by
    have nJ₀ : ‖J₀ ζ‖ ≤ q * ‖ζ‖ := by
      refine max_le ?_ (nσ ζ)
      change ‖h • σ ζ‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (nσ ζ)
    change ‖√(2 * h) • J₀ ζ‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), σe]
    gcongr
  have nΔ : ∀ ζ, ‖p + J ζ‖ ≤ √h * (c * (G + ‖ζ‖)) := fun ζ => by
    refine (norm_add_le _ _).trans ((add_le_add np (nJ ζ)).trans ?_)
    have r0 := norm_nonneg ζ
    have g0 := sqrt_nonneg 2
    rw [hc]
    have a1 : h * G ≤ √h * G := by gcongr
    have a2 : 0 ≤ √h * (√2 * q * G) := by positivity
    have a3 : 0 ≤ √h * ‖ζ‖ := by positivity
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ ψ z := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = fderiv ℝ (fderiv ℝ ψ) z := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = B * exp (θ * V z) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have nD : ‖D‖ ≤ W := by
    rw [hD, norm_fderiv1, hW]; exact (le_dn (by norm_num) ψ z).trans (hB z)
  have nH : ∀ x y, |H x y| ≤ W * ‖x‖ * ‖y‖ := fun x y => by
    rw [hH, hW]
    refine (second_le ψ z x y).trans ?_
    have : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ B * exp (θ * V z) := (le_dn (by norm_num) ψ z).trans (hB z)
    gcongr
  obtain ⟨qi, qm⟩ := quad_mean D H p J
  -- the remainder of Taylor's formula
  let R : F → ℝ := fun ζ => ψ (stQ s Q h z ζ) - ψ z - (D (p + J ζ) + 1 / 2 * H (p + J ζ) (p + J ζ))
  have ms : Measurable fun ζ => ψ (stQ s Q h z ζ) := hψ.continuous.measurable.comp (cont_st1 cs cQ h z).measurable
  have Rb : ∀ ζ, ‖R ζ‖ ≤ (h * √h * (B * P)) * exp (1 / 4 * ‖ζ‖ ^ 2) := by
    intro ζ
    have r0 := norm_nonneg ζ
    have s1 : ‖p + J ζ‖ ^ 2 ≤ 2 * c ^ 2 * h * (G ^ 2 + ‖ζ‖ ^ 2) := by
      calc _ ≤ (√h * (c * (G + ‖ζ‖))) ^ 2 := by gcongr; exact nΔ ζ
        _ = h * (c ^ 2 * (G + ‖ζ‖) ^ 2) := by rw [mul_pow, hsq]; ring
        _ ≤ h * (c ^ 2 * (2 * (G ^ 2 + ‖ζ‖ ^ 2))) := by
            gcongr; nlinarith [sq_nonneg (G - ‖ζ‖)]
        _ = _ := by ring
    have t := taylor3 hψ z (p + J ζ) (M := B * exp (θ * L + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2))) (by
      intro t ht
      refine (le_dn le_rfl ψ _).trans ((hB _).trans ?_)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) B0
      have a1 : ‖t • (p + J ζ)‖ ^ 2 ≤ 2 * c ^ 2 * h * (G ^ 2 + ‖ζ‖ ^ 2) := by
        refine le_trans ?_ s1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have := mul_le_of_le_one_left (norm_nonneg (p + J ζ)) ht.2
        have := mul_nonneg ht.1 (norm_nonneg (p + J ζ))
        gcongr
      have a2 : V (z + t • (p + J ζ)) ≤ L + A * (2 * c ^ 2 * h * (G ^ 2 + ‖ζ‖ ^ 2)) :=
        (shift _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a1 A0))
      have a3 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ G ^ 2 + ‖ζ‖ ^ 2)
      have a4 := mul_le_mul_of_nonneg_left a2 θ0
      linarith)
    have e : R ζ = ψ (z + (p + J ζ)) - ψ z - fderiv ℝ ψ z (p + J ζ) -
        1 / 2 * fderiv ℝ (fderiv ℝ ψ) z (p + J ζ) (p + J ζ) := by
      simp only [R, stpe, hD, hH]; ring
    rw [e]
    refine t.trans ?_
    have cu := cube_le (by norm_num : (0 : ℝ) < 1 / 8) G0 r0
    rw [← hT] at cu
    have n3 : ‖p + J ζ‖ ^ 3 ≤ h * √h * (c ^ 3 * (T * exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)))) := by
      calc _ ≤ (√h * (c * (G + ‖ζ‖))) ^ 3 := by gcongr; exact nΔ ζ
        _ = (√h ^ 2 * √h) * (c ^ 3 * (G + ‖ζ‖) ^ 3) := by ring
        _ ≤ _ := by rw [hsq]; gcongr
    have ex : exp (θ * L + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) * exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) =
        exp (θ * L + 1 / 4 * G ^ 2) * exp (1 / 4 * ‖ζ‖ ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    calc _ ≤ B * exp (θ * L + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) *
          (h * √h * (c ^ 3 * (T * exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2))))) := by gcongr
      _ = h * √h * (B * c ^ 3 * T) * (exp (θ * L + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) *
          exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2))) := by ring
      _ = _ := by rw [ex, hP]; ring
  have mR : Measurable R := (ms.sub_const _).sub (by fun_prop)
  have iR : Integrable R (stdGaussian F) :=
    (exp_sq_int.const_mul _).mono' mR.aestronglyMeasurable (.of_forall Rb)
  have IR : |∫ ζ, R ζ ∂stdGaussian F| ≤ h * √h * (B * P) * I := by
    refine (norm_integral_le_of_norm_le (exp_sq_int.const_mul _) (.of_forall Rb)).trans (le_of_eq ?_)
    rw [integral_const_mul, hI]
  have ex : Op s Q (1 / n) ψ z - ψ z = (∫ ζ, R ζ ∂stdGaussian F) + (D p + 1 / 2 * H p p +
      1 / 2 * ∑ i, H (J (stdOrthonormalBasis ℝ F i)) (J (stdOrthonormalBasis ℝ F i))) := by
    rw [Op, ← hh, ← qm, ← integral_add iR qi]
    have : (fun ζ => ψ (stQ s Q h z ζ)) =
        fun ζ => (R ζ + (D (p + J ζ) + 1 / 2 * H (p + J ζ) (p + J ζ))) + ψ z := by
      funext ζ; simp only [R]; ring
    have iS : Integrable (fun ζ => R ζ + (D (p + J ζ) + 1 / 2 * H (p + J ζ) (p + J ζ))) (stdGaussian F) :=
      iR.add qi
    rw [this, integral_add iS (integrable_const _)]
    simp
  -- the generator
  have pe : p = h • ((z.2, b) + h • (b, (0 : E))) := by
    refine Prod.ext ?_ ?_
    · change h • z.2 + h ^ 2 • b = h • (z.2 + h • b)
      module
    · change h • b = h • (b + h • (0 : E))
      module
  have Dp : D p = h * (D (z.2, b) + h * D (b, 0)) := by
    rw [pe, map_smul, map_add, map_smul]; simp only [smul_eq_mul]
  have Je : ∀ e : F, J e = √(2 * h) • (((0 : E), σ e) + h • (σ e, (0 : E))) := fun e => by
    rw [hJ]
    refine Prod.ext ?_ ?_
    · change √(2 * h) • h • σ e = √(2 * h) • ((0 : E) + h • σ e)
      module
    · change √(2 * h) • σ e = √(2 * h) • (σ e + h • (0 : E))
      module
  have He : ∀ e : F, H (J e) (J e) = 2 * h * (H (0, σ e) (0, σ e) +
      (h * H (0, σ e) (σ e, 0) + h * H (σ e, 0) (0, σ e) + h ^ 2 * H (σ e, 0) (σ e, 0))) := fun e => by
    have : √(2 * h) * √(2 * h) = 2 * h := mul_self_sqrt (by positivity)
    rw [Je, bil_expand, this]
  have ne : ∀ i, ‖stdOrthonormalBasis ℝ F i‖ = 1 := (stdOrthonormalBasis ℝ F).orthonormal.1
  have n01 : ∀ i, ‖((0 : E), σ (stdOrthonormalBasis ℝ F i))‖ ≤ q ∧ ‖(σ (stdOrthonormalBasis ℝ F i), (0 : E))‖ ≤ q := fun i => by
    have := nσ (stdOrthonormalBasis ℝ F i)
    rw [ne, mul_one] at this
    constructor <;> simp [Prod.norm_def, this, q0]
  have qb : ∀ x y : E × E, ‖x‖ ≤ q → ‖y‖ ≤ q → |H x y| ≤ W * q ^ 2 := fun x y hx hy => by
    refine (nH x y).trans ?_
    calc _ ≤ W * q * q := by gcongr
      _ = W * q ^ 2 := by ring
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑ i, (h * H (0, σ (stdOrthonormalBasis ℝ F i)) (σ (stdOrthonormalBasis ℝ F i), 0) +
      h * H (σ (stdOrthonormalBasis ℝ F i), 0) (0, σ (stdOrthonormalBasis ℝ F i)) +
      h ^ 2 * H (σ (stdOrthonormalBasis ℝ F i), 0) (σ (stdOrthonormalBasis ℝ F i), 0)) := ⟨_, rfl⟩
  have Zb : |Z| ≤ d * (3 * h * (W * q ^ 2)) := by
    rw [hZ]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (3 * h * (W * q ^ 2)) fun i _ => ?_).trans ?_)
    · obtain ⟨k1, k2⟩ := n01 i
      have a1 := qb _ _ k1 k2
      have a2 := qb _ _ k2 k1
      have a3 := qb _ _ k2 k2
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by positivity : 0 < h ^ 2)]
      have a4 : h ^ 2 * |H (σ (stdOrthonormalBasis ℝ F i), 0) (σ (stdOrthonormalBasis ℝ F i), 0)| ≤ h * (W * q ^ 2) := by
        have : h ^ 2 ≤ h := by nlinarith
        gcongr
      have a5 := mul_le_mul_of_nonneg_left a1 h0.le
      have a6 := mul_le_mul_of_nonneg_left a2 h0.le
      linarith
    · simp [hd]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ i, dir (0, stdOrthonormalBasis ℝ E i) (dir (0, fr Q z.1 (stdOrthonormalBasis ℝ E i)) ψ) z :=
    ⟨_, rfl⟩
  have sumH : ∑ i, H (J (stdOrthonormalBasis ℝ F i)) (J (stdOrthonormalBasis ℝ F i)) = 2 * h * (X + Z) := by
    have tr := trace (H.bilinearComp (ContinuousLinearMap.inr ℝ E E) (ContinuousLinearMap.inr ℝ E E)) σ
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.inr_apply] at tr
    have eX : X = ∑ i, H (0, σ (stdOrthonormalBasis ℝ F i)) (0, σ (stdOrthonormalBasis ℝ F i)) := by
      rw [tr, hX]
      refine sum_congr rfl fun i _ => ?_
      rw [dir2 hψ, hH]; rfl
    rw [hZ, eX, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [He]
  have ge : genM s (fr Q) ψ z = D (z.2, b) + X := by
    have : D (z.2, b) = D (z.2, s z.1) - D (0, fr Q z.1 z.2) := by
      rw [← map_sub]; congr 1; simp [b]
    rw [genM, refM, ← hX, this, hD]; ring
  have fin : n * (Op s Q (1 / n) ψ z - ψ z) - genM s (fr Q) ψ z =
      n * (∫ ζ, R ζ ∂stdGaussian F) + h * D (b, 0) + n * (1 / 2 * H p p) + Z := by
    rw [ex, ge, sumH, Dp]
    linear_combination (D (z.2, b) + h * D (b, 0) + X + Z) * nh
  -- the four terms
  have t1 : |n * ∫ ζ, R ζ ∂stdGaussian F| ≤ √h * (B * P) * I := by
    rw [abs_mul, abs_of_pos n0]
    calc _ ≤ n * (h * √h * (B * P) * I) := by gcongr
      _ = (n * h) * (√h * (B * P) * I) := by ring
      _ = _ := by rw [nh, one_mul]
  have GG : G ≤ G ^ 2 := by nlinarith
  have t2 : |h * D (b, 0)| ≤ h * (W * G ^ 2) := by
    rw [abs_mul, abs_of_pos h0]
    have : ‖(b, (0 : E))‖ ≤ G ^ 2 := by
      have : ‖(b, (0 : E))‖ = ‖b‖ := by simp [Prod.norm_def]
      rw [this]; linarith [norm_nonneg z.2]
    have := (D.le_opNorm (b, 0)).trans (mul_le_mul nD this (norm_nonneg _) W0)
    gcongr; exact this
  have t3 : |n * (1 / 2 * H p p)| ≤ h * (2 * W * G ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos n0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : |H p p| ≤ W * (2 * h * G) * (2 * h * G) := by
      refine (nH p p).trans ?_
      gcongr
    calc _ ≤ n * (1 / 2 * (W * (2 * h * G) * (2 * h * G))) := by gcongr
      _ = (n * h) * (h * (2 * W * G ^ 2)) := by ring
      _ = _ := by rw [nh, one_mul]
  have t4 : |Z| ≤ h * (3 * d * q ^ 2 * W * G ^ 2) := by
    calc _ ≤ d * (3 * h * (W * q ^ 2)) := Zb
      _ = h * (3 * d * q ^ 2 * W * 1) := by ring
      _ ≤ _ := by gcongr; nlinarith
  rw [fin, ← hh]
  have s1 := abs_add_le (n * (∫ ζ, R ζ ∂stdGaussian F) + h * D (b, 0) + n * (1 / 2 * H p p)) Z
  have s2 := abs_add_three (n * (∫ ζ, R ζ ∂stdGaussian F)) (h * D (b, 0)) (n * (1 / 2 * H p p))
  calc _ ≤ √h * (B * P) * I + h * ((3 + 3 * d * q ^ 2) * (W * G ^ 2)) := by linarith
    _ ≤ √h * (B * P) * I + √h * ((3 + 3 * d * q ^ 2) * (W * G ^ 2)) := by gcongr
    _ = _ := by rw [hW]; ring

end RTS.FripTaylor
