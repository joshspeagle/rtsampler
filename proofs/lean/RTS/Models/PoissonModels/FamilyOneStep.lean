import RTS.Models.PoissonModels.ModelDefs

/-!
# One step against the generator at a fixed state (fifth part of `MdlDec`)

`gen_error`: one step of size `1/n` changes a smooth function `ψ` on average by `gen s γ ψ / n`, up to an error of relative size `1/√n`.
The derivatives of `ψ` up to order three may grow like `exp (θ V)` with any exponent `θ`. The state `z` is fixed, and the constant and the
smallest `n` depend on it. This is enough for the limit `n → ∞` at every state. (`ChainGenerator.gen_error` is uniform in the state, but it
asks for a small exponent and for an energy that bounds the squares of the velocity and of the force.)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlDecGen

open ShiftedNoise KineticChain Schedules DerivNorm ChainGenerator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : E → E} {γ : ℝ} {V : E × E → ℝ}

set_option maxHeartbeats 1200000 in
theorem gen_error (cs : Continuous s) (γ0 : 0 < γ) {A : ℝ} (shift : ∀ z w : E × E, V (z + w) ≤ 2 * V z + A * (1 + ‖w‖ ^ 2))
    {θ : ℝ} (θ0 : 0 ≤ θ) (z : E × E) : ∃ (D : ℝ) (N : ℕ), ∀ n ≥ N, ∀ (ψ : E × E → ℝ) (B : ℝ), ContDiff ℝ ∞ ψ →
      (∀ z, dn 3 ψ z ≤ B * exp (θ * V z)) → |n * (Ex s γ n ψ 1 z - ψ z) - gen s γ ψ z| ≤ D * B * √(1 / n) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 + √(2 * γ) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  let b : E := s z.1 - γ • z.2
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + ‖z.2‖ + ‖b‖ := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by rw [hG]; linarith [norm_nonneg z.2, norm_nonneg b]
  have G0 : 0 ≤ G := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; exact Nat.cast_nonneg _
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ζ : E, exp (1 / 4 * ‖ζ‖ ^ 2) ∂stdGaussian E := ⟨_, rfl⟩
  have I0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun _ => (exp_pos _).le
  obtain ⟨T, hT⟩ : ∃ T, T = 6 * exp (1 / (2 * (1 / 8 : ℝ))) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = c ^ 3 * T * exp (θ * (2 * V z + |A|) + 1 / 4 * G ^ 2) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨P * I + (3 + 3 * γ * d) * (exp (θ * V z) * G ^ 2), ⌈16 * (θ * |A| * c ^ 2)⌉₊ + 1, ?_⟩
  intro n hn ψ B hψ hB
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((dn_nonneg 3 ψ 0).trans (hB 0)) (exp_pos _)
  have nN : 16 * (θ * |A| * c ^ 2) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_pos _).trans_le hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / (n : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one n0]; exact n1
  have nh : n * h = 1 := by rw [hh]; field_simp
  have hsmall : θ * |A| * (2 * c ^ 2 * h) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right nN h0.le
    rw [nh] at this; linarith
  have hsq := sq_sqrt h0.le
  have hs0 : 0 < √h := sqrt_pos.mpr h0
  have hsh : h ≤ √h := by nlinarith [sqrt_le_one.mpr h1]
  -- the increment of one step
  let p : E × E := (h • z.2 + h ^ 2 • b, h • b)
  let J₀ : E →L[ℝ] E × E := (h • ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  let J : E →L[ℝ] E × E := √(2 * γ * h) • J₀
  have hJ : ∀ ζ, J ζ = (√(2 * γ * h) • h • ζ, √(2 * γ * h) • ζ) := fun ζ => rfl
  have stpe : ∀ ζ, stp s γ h z ζ = z + (p + J ζ) := by
    intro ζ
    rw [hJ]
    refine Prod.ext ?_ ?_
    · change z.1 + h • ((1 - γ * h) • z.2 + h • s z.1 + √(2 * γ * h) • ζ) =
        z.1 + (h • z.2 + h ^ 2 • (s z.1 - γ • z.2) + √(2 * γ * h) • h • ζ)
      module
    · change (1 - γ * h) • z.2 + h • s z.1 + √(2 * γ * h) • ζ =
        z.2 + (h • (s z.1 - γ • z.2) + √(2 * γ * h) • ζ)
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
  have σe : √(2 * γ * h) = √(2 * γ) * √h := sqrt_mul (by positivity) h
  have nJ : ∀ ζ, ‖J ζ‖ ≤ √(2 * γ) * √h * ‖ζ‖ := fun ζ => by
    have nJ₀ : ‖J₀ ζ‖ ≤ ‖ζ‖ := by
      refine max_le ?_ le_rfl
      change ‖h • ζ‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]; exact mul_le_of_le_one_left (norm_nonneg _) h1
    change ‖√(2 * γ * h) • J₀ ζ‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), σe]
    gcongr
  have nΔ : ∀ ζ, ‖p + J ζ‖ ≤ √h * (c * (G + ‖ζ‖)) := fun ζ => by
    refine (norm_add_le _ _).trans ((add_le_add np (nJ ζ)).trans ?_)
    have r0 := norm_nonneg ζ
    have g0 := sqrt_nonneg (2 * γ)
    rw [hc]
    have a1 : h * G ≤ √h * G := by gcongr
    have a2 : 0 ≤ √h * (√(2 * γ) * G) := by positivity
    have a3 : 0 ≤ √h * ‖ζ‖ := by positivity
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ ψ z := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℝ (fderiv ℝ ψ) z := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = B * exp (θ * V z) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have nD : ‖D‖ ≤ W := by
    rw [hD, norm_fderiv1, hW]; exact (le_dn (by norm_num) ψ z).trans (hB z)
  have nQ : ∀ x y, |Q x y| ≤ W * ‖x‖ * ‖y‖ := fun x y => by
    rw [hQ, hW]
    refine (second_le ψ z x y).trans ?_
    have : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ B * exp (θ * V z) := (le_dn (by norm_num) ψ z).trans (hB z)
    gcongr
  obtain ⟨qi, qm⟩ := quad_mean D Q p J
  -- the remainder of Taylor's formula
  let R : E → ℝ := fun ζ => ψ (stp s γ h z ζ) - ψ z - (D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ))
  have ms : Measurable fun ζ => ψ (stp s γ h z ζ) := hψ.continuous.measurable.comp
    ((continuous_stp cs).measurable.comp (measurable_const.prodMk measurable_id))
  have Rb : ∀ ζ, ‖R ζ‖ ≤ (h * √h * (B * P)) * exp (1 / 4 * ‖ζ‖ ^ 2) := by
    intro ζ
    have r0 := norm_nonneg ζ
    have s1 : ‖p + J ζ‖ ^ 2 ≤ 2 * c ^ 2 * h * (G ^ 2 + ‖ζ‖ ^ 2) := by
      calc _ ≤ (√h * (c * (G + ‖ζ‖))) ^ 2 := by gcongr; exact nΔ ζ
        _ = h * (c ^ 2 * (G + ‖ζ‖) ^ 2) := by rw [mul_pow, hsq]; ring
        _ ≤ h * (c ^ 2 * (2 * (G ^ 2 + ‖ζ‖ ^ 2))) := by
            gcongr; nlinarith [sq_nonneg (G - ‖ζ‖)]
        _ = _ := by ring
    have t := taylor3 hψ z (p + J ζ) (M := B * exp (θ * (2 * V z + |A|) + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2))) (by
      intro t ht
      refine (le_dn le_rfl ψ _).trans ((hB _).trans ?_)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) B0
      have a1 : ‖t • (p + J ζ)‖ ^ 2 ≤ 2 * c ^ 2 * h * (G ^ 2 + ‖ζ‖ ^ 2) := by
        refine le_trans ?_ s1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have := mul_le_of_le_one_left (norm_nonneg (p + J ζ)) ht.2
        have := mul_nonneg ht.1 (norm_nonneg (p + J ζ))
        gcongr
      have a2 : V (z + t • (p + J ζ)) ≤ 2 * V z + |A| * (1 + 2 * c ^ 2 * h * (G ^ 2 + ‖ζ‖ ^ 2)) := by
        refine (shift _ _).trans (add_le_add le_rfl ?_)
        refine (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg A)
      have a3 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ G ^ 2 + ‖ζ‖ ^ 2)
      have a4 := mul_le_mul_of_nonneg_left a2 θ0
      linarith)
    have e : R ζ = ψ (z + (p + J ζ)) - ψ z - fderiv ℝ ψ z (p + J ζ) -
        1 / 2 * fderiv ℝ (fderiv ℝ ψ) z (p + J ζ) (p + J ζ) := by
      simp only [R, stpe, hD, hQ]; ring
    rw [e]
    refine t.trans ?_
    have cu := cube_le (by norm_num : (0 : ℝ) < 1 / 8) G0 r0
    rw [← hT] at cu
    have n3 : ‖p + J ζ‖ ^ 3 ≤ h * √h * (c ^ 3 * (T * exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)))) := by
      calc _ ≤ (√h * (c * (G + ‖ζ‖))) ^ 3 := by gcongr; exact nΔ ζ
        _ = (√h ^ 2 * √h) * (c ^ 3 * (G + ‖ζ‖) ^ 3) := by ring
        _ ≤ _ := by rw [hsq]; gcongr
    have ex : exp (θ * (2 * V z + |A|) + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) * exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) =
        exp (θ * (2 * V z + |A|) + 1 / 4 * G ^ 2) * exp (1 / 4 * ‖ζ‖ ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    calc _ ≤ B * exp (θ * (2 * V z + |A|) + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) *
          (h * √h * (c ^ 3 * (T * exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2))))) := by gcongr
      _ = h * √h * (B * c ^ 3 * T) * (exp (θ * (2 * V z + |A|) + 1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2)) *
          exp (1 / 8 * (G ^ 2 + ‖ζ‖ ^ 2))) := by ring
      _ = _ := by rw [ex, hP]; ring
  have mR : Measurable R := (ms.sub_const _).sub (by fun_prop)
  have iR : Integrable R (stdGaussian E) :=
    (exp_sq_int.const_mul _).mono' mR.aestronglyMeasurable (.of_forall Rb)
  have IR : |∫ ζ, R ζ ∂stdGaussian E| ≤ h * √h * (B * P) * I := by
    refine (norm_integral_le_of_norm_le (exp_sq_int.const_mul _) (.of_forall Rb)).trans (le_of_eq ?_)
    rw [integral_const_mul, hI]
  have ex : Ex s γ n ψ 1 z - ψ z = (∫ ζ, R ζ ∂stdGaussian E) + (D p + 1 / 2 * Q p p +
      1 / 2 * ∑ i, Q (J (stdOrthonormalBasis ℝ E i)) (J (stdOrthonormalBasis ℝ E i))) := by
    rw [Ex_one cs hψ.continuous.measurable, ← hh, ← qm, ← integral_add iR qi]
    have : (fun ζ => ψ (stp s γ h z ζ)) =
        fun ζ => (R ζ + (D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ))) + ψ z := by
      funext ζ; simp only [R]; ring
    have iS : Integrable (fun ζ => R ζ + (D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ))) (stdGaussian E) :=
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
  have Je : ∀ e : E, J e = √(2 * γ * h) • (((0 : E), e) + h • (e, (0 : E))) := fun e => by
    rw [hJ]
    refine Prod.ext ?_ ?_
    · change √(2 * γ * h) • h • e = √(2 * γ * h) • ((0 : E) + h • e)
      module
    · change √(2 * γ * h) • e = √(2 * γ * h) • (e + h • (0 : E))
      module
  have Qe : ∀ e : E, Q (J e) (J e) = 2 * γ * h * (Q (0, e) (0, e) +
      (h * Q (0, e) (e, 0) + h * Q (e, 0) (0, e) + h ^ 2 * Q (e, 0) (e, 0))) := fun e => by
    have : √(2 * γ * h) * √(2 * γ * h) = 2 * γ * h := mul_self_sqrt (by positivity)
    rw [Je, bil_expand, this]
  have ne : ∀ i, ‖stdOrthonormalBasis ℝ E i‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1
  have n01 : ∀ e : E, ‖e‖ = 1 → ‖((0 : E), e)‖ ≤ 1 ∧ ‖(e, (0 : E))‖ ≤ 1 := fun e he => by
    constructor <;> simp [Prod.norm_def, he]
  have qb : ∀ x y : E × E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |Q x y| ≤ W := fun x y hx hy => by
    refine (nQ x y).trans ?_
    calc _ ≤ W * 1 * 1 := by gcongr
      _ = W := by ring
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑ i, (h * Q (0, stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i, 0) +
      h * Q (stdOrthonormalBasis ℝ E i, 0) (0, stdOrthonormalBasis ℝ E i) +
      h ^ 2 * Q (stdOrthonormalBasis ℝ E i, 0) (stdOrthonormalBasis ℝ E i, 0)) := ⟨_, rfl⟩
  have Zb : |Z| ≤ d * (3 * h * W) := by
    rw [hZ]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (3 * h * W) fun i _ => ?_).trans ?_)
    · obtain ⟨k1, k2⟩ := n01 _ (ne i)
      have a1 := qb _ _ k1 k2
      have a2 := qb _ _ k2 k1
      have a3 := qb _ _ k2 k2
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by positivity : 0 < h ^ 2)]
      have a4 : h ^ 2 * |Q (stdOrthonormalBasis ℝ E i, 0) (stdOrthonormalBasis ℝ E i, 0)| ≤ h * W := by
        have : h ^ 2 ≤ h := by nlinarith
        gcongr
      have a5 := mul_le_mul_of_nonneg_left a1 h0.le
      have a6 := mul_le_mul_of_nonneg_left a2 h0.le
      linarith
    · simp [hd]
  have sumQ : ∑ i, Q (J (stdOrthonormalBasis ℝ E i)) (J (stdOrthonormalBasis ℝ E i)) =
      2 * γ * h * (lapV ψ z + Z) := by
    rw [hZ, lapV, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [Qe, hQ]
  have ge : gen s γ ψ z = D (z.2, b) + γ * lapV ψ z := by rw [gen, hD]
  have fin : n * (Ex s γ n ψ 1 z - ψ z) - gen s γ ψ z =
      n * (∫ ζ, R ζ ∂stdGaussian E) + h * D (b, 0) + n * (1 / 2 * Q p p) + γ * Z := by
    rw [ex, ge, sumQ, Dp]
    linear_combination (D (z.2, b) + h * D (b, 0) + γ * lapV ψ z + γ * Z) * nh
  -- the four terms
  have t1 : |n * ∫ ζ, R ζ ∂stdGaussian E| ≤ √h * (B * P) * I := by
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
  have t3 : |n * (1 / 2 * Q p p)| ≤ h * (2 * W * G ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos n0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : |Q p p| ≤ W * (2 * h * G) * (2 * h * G) := by
      refine (nQ p p).trans ?_
      gcongr
    calc _ ≤ n * (1 / 2 * (W * (2 * h * G) * (2 * h * G))) := by gcongr
      _ = (n * h) * (h * (2 * W * G ^ 2)) := by ring
      _ = _ := by rw [nh, one_mul]
  have t4 : |γ * Z| ≤ h * (3 * γ * d * W * G ^ 2) := by
    rw [abs_mul, abs_of_pos γ0]
    calc _ ≤ γ * (d * (3 * h * W)) := by gcongr
      _ = h * (3 * γ * d * W * 1) := by ring
      _ ≤ _ := by gcongr; nlinarith
  rw [fin, ← hh]
  have s1 := abs_add_le (n * (∫ ζ, R ζ ∂stdGaussian E) + h * D (b, 0) + n * (1 / 2 * Q p p)) (γ * Z)
  have s2 := abs_add_three (n * (∫ ζ, R ζ ∂stdGaussian E)) (h * D (b, 0)) (n * (1 / 2 * Q p p))
  calc _ ≤ √h * (B * P) * I + h * ((3 + 3 * γ * d) * (W * G ^ 2)) := by linarith
    _ ≤ √h * (B * P) * I + √h * ((3 + 3 * γ * d) * (W * G ^ 2)) := by gcongr
    _ = _ := by rw [hW]; ring

/-- The error of one step vanishes at every state, for a sequence of functions with a common bound. -/
theorem gen_vanishes (cs : Continuous s) (γ0 : 0 < γ) {A : ℝ}
    (shift : ∀ z w : E × E, V (z + w) ≤ 2 * V z + A * (1 + ‖w‖ ^ 2)) {θ B : ℝ} (θ0 : 0 ≤ θ) {ψ : ℕ → E × E → ℝ} {N : ℕ}
    (hψ : ∀ n ≥ N, ContDiff ℝ ∞ (ψ n) ∧ ∀ z, dn 3 (ψ n) z ≤ B * exp (θ * V z)) (z : E × E) :
    Tendsto (fun n : ℕ => n * (Ex s γ n (ψ n) 1 z - ψ n z) - gen s γ (ψ n) z) atTop (𝓝 0) := by
  obtain ⟨D, N', hD⟩ := gen_error cs γ0 shift θ0 z
  have t : Tendsto (fun n : ℕ => D * B * √(1 / n)) atTop (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (D * B)
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_ge_atTop (max N N')] with n hn
  obtain ⟨c, b⟩ := hψ n ((le_max_left _ _).trans hn)
  exact hD n ((le_max_right _ _).trans hn) (ψ n) B c b

end RTS.MdlDecGen
