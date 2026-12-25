import RTS.Bias.SmallArcs.SmallArcPoisson
import RTS.Bias.Shadow.ShadowGaussianFourthOrder

/-!
# The clean bias at small trajectory length (paper: `res:clean-series`)

`Sol S φ a` is the Poisson equation `eq:poisson` for the exact flow of arc `S` on `N(0, I_D)`. For `D ≥ 2` and small
`S` it has a solution, and every solution gives the series of the bias through `S⁴` with an error of order `S⁶`
(`clean_series`). No smoothness of the solution in `S` is assumed. The bias of a composition with the pair `(α₂, β₂)`
is `12 β₂` times that of DKD at every `S` (`scheme`), hence `-1/2` for KDK (`kdk`).
-/

open Real Set MeasureTheory Measure Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CleanSeries

open Sampler FlowMap RadialChain CleanSeriesPath CleanSeriesLip CleanSeriesGap CleanSeriesTaylor CleanSeriesMoments
    CleanSeriesPoly
  CleanSeriesSource
open GaussianStart (L0 mm qq)
open ShadowDensity (fld)
open ShadowThm (scr Hess)
open ShadowMain (phiW)
open KdkGeneral (phiD phiK)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Poisson equation `eq:poisson` on `N(0, I_D)` for the exact flow of arc `S` and the modifier `φ`: `a ∈ L²(π)`
has mean zero and `a - P_S a = P_S φ - φ̄`, with `P_S f (x) = E_u f(φ_S(x, u))` and `φ̄(x) = E_u φ(x, u)`. -/
structure Sol (S : ℝ) (φ : Phase E → ℝ) (a : E → ℝ) : Prop where
  lp : MemLp a 2 (stdGaussian E)
  mean : ∫ x, a x ∂stdGaussian E = 0
  eq : ∀ᵐ x ∂stdGaussian E, a x - ∫ u : Dir E, a (flow (fld (scr L0)) S (x, u)).1 ∂unif E =
    ∫ u : Dir E, φ (flow (fld (scr L0)) S (x, u)) ∂unif E - ∫ u : Dir E, φ (x, u) ∂unif E

/-- The coefficient of `h²` in the bias of `E|x|²/D`: `⟨a, |x|² - D⟩ / D`. -/
noncomputable def bias (a : E → ℝ) : ℝ := (∫ x, a x * (‖x‖ ^ 2 - Module.finrank ℝ E) ∂stdGaussian E) / Module.finrank ℝ E

/-- The series of `eq:clean-series`. -/
noncomputable def series (D S : ℝ) : ℝ :=
  -(1 / (6 * (D - 1))) + S ^ 2 / (6 * (D - 1) ^ 3 * (D + 2)) +
    (2 * D ^ 2 - 13 * D - 9) * S ^ 4 / (60 * (D - 1) ^ 5 * (D + 2) ^ 2)

theorem cod_inv (hD : 2 ≤ Module.finrank ℝ E) : (cod E : ℝ)⁻¹ = cD (Module.finrank ℝ E) := by
  have : (cod E : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by rw [cod, Nat.cast_sub (by omega)]; simp
  rw [this, cD, one_div]

theorem fld_eq (hD : 2 ≤ Module.finrank ℝ E) : fld (scr (L0 : E → ℝ)) = pull (cD (Module.finrank ℝ E)) := by
  funext x
  rw [fld, ShadowGauss.scr_L0, cod_inv hD, pull]; module

theorem phiD_eq (hD : 2 ≤ Module.finrank ℝ E) :
    (fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) = phG (cD (Module.finrank ℝ E)) := by
  funext z
  rw [ShadowGauss.phiD_L0, cod_inv hD, phG, mm, qq]

/-! ### The schemes -/

/-- `φ` for the pair `(α₂, β₂)` is `12 β₂ φ^DKD` plus a constant on the Gaussian. -/
theorem phiW_eq (α β : ℝ) (z : Phase E) : phiW α β (Hess L0) (scr L0) z =
    12 * β * phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2 + (α + β / 2) := by
  have h1 : ⟪(z.2 : E), Hess L0 z.1 z.2⟫ = 1 := by
    rw [ShadowGauss.Hess_L0, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, norm_dir]; norm_num
  rw [phiW, phiD, h1]; ring

variable [Nontrivial E]

theorem Sol.smul (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} {φ ψ : Phase E → ℝ} (cφ : Continuous φ)
    {a : E → ℝ} (h : Sol S φ a) {r k : ℝ}
    (hψ : ∀ z, ψ z = r * φ z + k) : Sol S ψ (fun x => r * a x) ∧ bias (fun x => r * a x) = r * bias a := by
  refine ⟨⟨h.lp.const_mul r, by rw [integral_const_mul, h.mean, mul_zero], ?_⟩, ?_⟩
  · have hF : LocallyLipschitz (fld (scr (L0 : E → ℝ))) := by rw [fld_eq hD]; exact pull_lip _
    filter_upwards [h.eq] with x hx
    have c1 : Continuous fun u : Dir E => (x, u) := by fun_prop
    have i1 : Integrable (fun u : Dir E => φ (x, u)) (unif E) := SphereMoments.integrable_dir (cφ.comp c1)
    have i2 : Integrable (fun u : Dir E => φ (flow (fld (scr L0)) S (x, u))) (unif E) :=
      SphereMoments.integrable_dir (cφ.comp ((continuous_flow_right hF S).comp c1))
    simp only [hψ]
    rw [integral_add (i2.const_mul r) (integrable_const k), integral_add (i1.const_mul r) (integrable_const k),
        integral_const_mul,
      integral_const_mul, integral_const_mul]
    linear_combination r * hx
  · unfold bias
    simp only [mul_assoc, integral_const_mul]
    ring

theorem phiD_cont (hD : 2 ≤ Module.finrank ℝ E) :
    Continuous fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2 := by
  rw [phiD_eq hD]; exact phG_cont

/-- **`res:clean-series`(ii)**: at every `S` and `D ≥ 2`, `12 β₂` times a solution for DKD is a solution for the
composition with the pair `(α₂, β₂)`, and its bias is `12 β₂` times that of DKD. If `β₂ ≠ 0`, every solution for the
composition arises in this way. -/
theorem scheme (hD : 2 ≤ Module.finrank ℝ E) (S α β : ℝ) :
    (∀ a : E → ℝ, Sol S (fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) a →
      Sol S (phiW α β (Hess L0) (scr L0)) (fun x => 12 * β * a x) ∧ bias (fun x => 12 * β * a x) = 12 * β * bias a) ∧
    (β ≠ 0 → ∀ b : E → ℝ, Sol S (phiW α β (Hess L0) (scr L0)) b →
      ∃ a : E → ℝ, Sol S (fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) a ∧ b = (fun x => 12 * β * a x) ∧
        bias b = 12 * β * bias a) := by
  refine ⟨fun a h => h.smul hD (phiD_cont hD) (phiW_eq α β), fun hβ b h => ?_⟩
  have cW : Continuous (phiW α β (Hess (L0 : E → ℝ)) (scr L0)) := by
    have := ((phiD_cont hD (E := E)).const_mul (12 * β)).add_const (α + β / 2)
    exact this.congr fun z => (phiW_eq α β z).symm
  have e : ∀ z : Phase E, phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2 =
      (12 * β)⁻¹ * phiW α β (Hess L0) (scr L0) z + -((12 * β)⁻¹ * (α + β / 2)) := fun z => by
    rw [phiW_eq]; field_simp; ring
  obtain ⟨h1, h2⟩ := h.smul hD cW (ψ := fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) e
  refine ⟨_, h1, ?_, ?_⟩
  · funext x; field_simp
  · rw [h2]; field_simp

/-- **`res:clean-series`(i)**: the bias of KDK is `-1/2` times that of DKD at every `S` and `D ≥ 2`. -/
theorem kdk (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) (a : E → ℝ)
    (h : Sol S (fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) a) :
    Sol S (fun z : Phase E => phiK (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) (fun x => -(1 / 2) * a x) ∧
      bias (fun x => -(1 / 2) * a x) = -(1 / 2) * bias a := by
  have h1 := (scheme hD S (1 / 12) (-(1 / 24))).1 a h
  have e : phiW (1 / 12) (-(1 / 24)) (Hess (L0 : E → ℝ)) (scr L0) =
      fun z : Phase E => phiK (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2 :=
    funext fun z => ShadowThm.phiK_eq z
  rw [e] at h1
  norm_num at h1 ⊢
  exact h1

/-! ### The approximate solution -/

section approx

variable (hD : 2 ≤ Module.finrank ℝ E)

variable (E) in
/-- The polynomial solution `a₀ + S² a₂ + S⁴ a₄` up to a constant. -/
noncomputable def asol (S : ℝ) (x : E) : ℝ :=
  -(cD (Module.finrank ℝ E) * eD (Module.finrank ℝ E) / 24) * (‖x‖ ^ 2) ^ 2 +
    S ^ 2 * (p3 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 3 + p2 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 2 +
        p1 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 1) +
    S ^ 4 * (q4 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 4 + q3 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 3 +
      q2 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 2 + q1 (Module.finrank ℝ E) * (‖x‖ ^ 2) ^ 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem ev_sum (S : ℝ) (z : Phase E) : ev (La E) z + S ^ 2 * ev (Lb E) z + S ^ 4 * ev (Lc E) z =
    asol E S z.1 + phG (cD (Module.finrank ℝ E)) z := by
  simp only [ev, evL, La, Lb, Lc, A0, B0, C0, asol, phG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem asol_cont (S : ℝ) : Continuous (asol E S) := by unfold asol; fun_prop

theorem pow_memLp (k : ℕ) : MemLp (fun x : E => (‖x‖ ^ 2) ^ k) 2 (stdGaussian E) := by
  obtain ⟨L, h⟩ := pow_cls (E := E) (lam := 1) one_pos k
  exact Cls.memLp zero_le_one h

theorem asol_memLp (S : ℝ) : MemLp (asol E S) 2 (stdGaussian E) :=
  (((pow_memLp 2).const_mul _).add ((((((pow_memLp 3).const_mul _).add ((pow_memLp 2).const_mul _)).add
    ((pow_memLp 1).const_mul _)).const_mul (S ^ 2)))).add ((((((pow_memLp 4).const_mul _).add ((pow_memLp 3).const_mul _)).add
      ((pow_memLp 2).const_mul _)).add ((pow_memLp 1).const_mul _)).const_mul (S ^ 4))

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
theorem int3 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (r s : ℝ) : ∫ u, (f u + r * g u + s * h u) ∂μ = ∫ u, f u ∂μ + r * ∫ u, g u ∂μ + s * ∫ u, h u ∂μ := by
  have i1 : Integrable (fun u => f u + r * g u) μ := hf.add (hg.const_mul r)
  rw [integral_add i1 (hh.const_mul s), integral_add hf (hg.const_mul r), integral_const_mul, integral_const_mul]

include hD

theorem hcD : cD (Module.finrank ℝ E) * ((Module.finrank ℝ E : ℝ) - 1) = 1 := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  exact one_div_mul_cancel (by linarith)

theorem int_rem (N : ℕ) (l : List (ℝ × ℕ × ℕ)) (S : ℝ) (x : E) :
    ∫ u : Dir E, rem (cD (Module.finrank ℝ E)) N l S (x, u) ∂unif E =
      ∫ u : Dir E, ev l (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) ∂unif E -
        ∑ k ∈ Finset.range N, S ^ k / k.factorial * ∫ u : Dir E, ev (der E k l) (x, u) ∂unif E := by
  have i1 := SphereMoments.integrable_dir (slice_cont (hcD hD) hD (ev_cont (E := E) l) S x)
  have i2 : ∀ k ∈ Finset.range N, Integrable (fun u : Dir E => S ^ k / k.factorial * ev (der E k l) (x, u)) (unif E) :=
      fun k _ =>
    (SphereMoments.integrable_dir (ev_slice _ x)).const_mul _
  have e : ∀ u : Dir E, rem (cD (Module.finrank ℝ E)) N l S (x, u) = ev l (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) -
      ∑ k ∈ Finset.range N, S ^ k / k.factorial * ev (der E k l) (x, u) := fun u => rfl
  simp only [e]
  rw [integral_sub i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2]
  simp only [integral_const_mul]

/-- **The polynomial identities, assembled**: the averages of the Taylor polynomials cancel. -/
theorem key (S : ℝ) (x : E) :
    ∫ u : Dir E, rem (cD (Module.finrank ℝ E)) 8 (La E) S (x, u) ∂unif E +
      S ^ 2 * ∫ u : Dir E, rem (cD (Module.finrank ℝ E)) 6 (Lb E) S (x, u) ∂unif E +
      S ^ 4 * ∫ u : Dir E, rem (cD (Module.finrank ℝ E)) 4 (Lc E) S (x, u) ∂unif E =
    (∫ u : Dir E, asol E S (flow (pull (cD (Module.finrank ℝ E))) S (x, u)).1 ∂unif E +
      ∫ u : Dir E, phG (cD (Module.finrank ℝ E)) (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) ∂unif E) -
    (asol E S x + ∫ u : Dir E, phG (cD (Module.finrank ℝ E)) (x, u) ∂unif E) := by
  have sl : ∀ l, Integrable (fun u : Dir E => ev l (flow (pull (cD (Module.finrank ℝ E))) S (x, u))) (unif E) := fun l =>
    SphereMoments.integrable_dir (slice_cont (hcD hD) hD (ev_cont (E := E) l) S x)
  have s0 : ∀ l, Integrable (fun u : Dir E => ev l (x, u)) (unif E) := fun l => SphereMoments.integrable_dir (ev_slice l x)
  have j1 : Integrable (fun u : Dir E => asol E S (flow (pull (cD (Module.finrank ℝ E))) S (x, u)).1) (unif E) :=
    SphereMoments.integrable_dir (slice_cont (hcD hD) hD ((asol_cont (E := E) S).comp continuous_fst) S x)
  have j2 : Integrable
      (fun u : Dir E => phG (cD (Module.finrank ℝ E)) (flow (pull (cD (Module.finrank ℝ E))) S (x, u))) (unif E) :=
    SphereMoments.integrable_dir (slice_cont (hcD hD) hD phG_cont S x)
  have j3 : Integrable (fun u : Dir E => phG (cD (Module.finrank ℝ E)) (x, u)) (unif E) :=
    SphereMoments.integrable_dir (phG_cont.comp (continuous_const.prodMk continuous_id))
  have a1 : ∫ u : Dir E, asol E S (flow (pull (cD (Module.finrank ℝ E))) S (x, u)).1 ∂unif E +
      ∫ u : Dir E, phG (cD (Module.finrank ℝ E)) (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) ∂unif E =
      ∫ u : Dir E, ev (La E) (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) ∂unif E +
        S ^ 2 * ∫ u : Dir E, ev (Lb E) (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) ∂unif E +
        S ^ 4 * ∫ u : Dir E, ev (Lc E) (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) ∂unif E := by
    rw [← integral_add j1 j2, ← int3 (sl _) (sl _) (sl _)]
    exact integral_congr_ae (.of_forall fun u => (ev_sum S _).symm)
  have a2 : asol E S x + ∫ u : Dir E, phG (cD (Module.finrank ℝ E)) (x, u) ∂unif E =
      ∫ u : Dir E, ev (La E) (x, u) ∂unif E + S ^ 2 * ∫ u : Dir E, ev (Lb E) (x, u) ∂unif E +
        S ^ 4 * ∫ u : Dir E, ev (Lc E) (x, u) ∂unif E := by
    have : asol E S x = ∫ _ : Dir E, asol E S x ∂unif E := by simp
    rw [this, ← integral_add (integrable_const _) j3, ← int3 (s0 _) (s0 _) (s0 _)]
    exact integral_congr_ae (.of_forall fun u => (ev_sum S (x, u)).symm)
  rw [a1, a2, int_rem hD, int_rem hD, int_rem hD]
  have od : ∀ k, ∫ u : Dir E, ev (der E (2 * k + 1) (La E)) (x, u) ∂unif E = 0 ∧
      ∫ u : Dir E, ev (der E (2 * k + 1) (Lb E)) (x, u) ∂unif E = 0 ∧
      ∫ u : Dir E, ev (der E (2 * k + 1) (Lc E)) (x, u) ∂unif E = 0 := fun k =>
    ⟨odd_zero (fun z => (even_abc z).1) k x, odd_zero (fun z => (even_abc z).2.1) k x, odd_zero (fun z => (even_abc z).2.2) k x⟩
  obtain ⟨a11, b11, c11⟩ := od 0
  obtain ⟨a13, b13, c13⟩ := od 1
  obtain ⟨a15, b15, -⟩ := od 2
  obtain ⟨a17, -, -⟩ := od 3
  norm_num at a11 b11 c11 a13 b13 c13 a15 b15 a17
  have o2 := order2 hD x
  have o4 := order4 hD x
  have o6 := order6 hD x
  have z0 : ∀ l, der E 0 l = l := fun l => rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a11, b11, c11, a13, b13, c13, a15, b15, a17, o2, z0]
  norm_num [Nat.factorial]
  linear_combination -(S ^ 4) * o4 - S ^ 6 * o6

theorem mom_pair (k : ℕ) : ∫ x : E, (‖x‖ ^ 2) ^ k * (‖x‖ ^ 2 - Module.finrank ℝ E) ∂stdGaussian E = 2 * k * mom E k := by
  have i1 : Integrable (fun x : E => (‖x‖ ^ 2) ^ (k + 1)) (stdGaussian E) := (pow_memLp (k + 1)).integrable (by norm_num)
  have i0 : Integrable (fun x : E => (‖x‖ ^ 2) ^ k) (stdGaussian E) := (pow_memLp k).integrable (by norm_num)
  have e : ∀ x : E, (‖x‖ ^ 2) ^ k * (‖x‖ ^ 2 - Module.finrank ℝ E) =
      (‖x‖ ^ 2) ^ (k + 1) - Module.finrank ℝ E * (‖x‖ ^ 2) ^ k := fun x => by ring
  simp only [e]
  rw [integral_sub i1 (i0.const_mul _), integral_const_mul]
  have := mom_succ (hcD hD) hD k
  rw [mom, mom] at this
  rw [this, mom]; ring

/-- The pairing of the polynomial solution with `|x|² - D` is `D` times the series. -/
theorem asol_pair (S : ℝ) : ∫ x : E, asol E S x * (‖x‖ ^ 2 - Module.finrank ℝ E) ∂stdGaussian E =
    Module.finrank ℝ E * series (Module.finrank ℝ E) S := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have hc := hcD hD
  have m1 := mom_succ hc hD 0
  have m2 := mom_succ hc hD 1
  have m3 := mom_succ hc hD 2
  have m4 := mom_succ hc hD 3
  rw [mom_zero] at m1
  norm_num at m1 m2 m3 m4
  have mg := gR_memLp hc hD (E := E)
  have ip : ∀ k, Integrable (fun x : E => (‖x‖ ^ 2) ^ k * (‖x‖ ^ 2 - Module.finrank ℝ E)) (stdGaussian E) := fun k =>
    (pow_memLp k).integrable_mul mg
  have e : ∀ x : E, asol E S x * (‖x‖ ^ 2 - Module.finrank ℝ E) =
      ∑ i : Fin 8, (![-(cD (Module.finrank ℝ E) * eD (Module.finrank ℝ E) / 24), S ^ 2 * p3 (Module.finrank ℝ E),
        S ^ 2 * p2 (Module.finrank ℝ E), S ^ 2 * p1 (Module.finrank ℝ E), S ^ 4 * q4 (Module.finrank ℝ E),
        S ^ 4 * q3 (Module.finrank ℝ E), S ^ 4 * q2 (Module.finrank ℝ E), S ^ 4 * q1 (Module.finrank ℝ E)] : Fin 8 → ℝ) i *
        ((‖x‖ ^ 2) ^ ((![2, 3, 2, 1, 4, 3, 2, 1] : Fin 8 → ℕ) i) * (‖x‖ ^ 2 - Module.finrank ℝ E)) := fun x => by
    simp only [Fin.sum_univ_eight, asol]
    simp
    ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (ip _).const_mul _]
  simp only [integral_const_mul, mom_pair hD, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, m1, m2, m3, m4]
  obtain ⟨D, hDD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← hDD] at D2 ⊢
  have h0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D + 2 ≠ 0 := by linarith
  have h4 : D + 4 ≠ 0 := by linarith
  have h6 : D + 6 ≠ 0 := by linarith
  simp only [cD, eD, p1, p2, p3, q1, q2, q3, q4, series]
  push_cast
  field_simp
  ring

/-- The defect of the polynomial solution as an element of `L²(π)`. -/
theorem defect_bound {S : ℝ} (S0 : 0 ≤ S) : ∃ w : Lp ℝ 2 (stdGaussian E),
    ‖w‖ ≤ (nm E (der E 8 (La E)) + nm E (der E 6 (Lb E)) + nm E (der E 4 (Lc E))) * S ^ 8 ∧ ∀ᵐ x ∂stdGaussian E,
      w x = (∫ u : Dir E, asol E S (flow (pull (cD (Module.finrank ℝ E))) S (x, u)).1 ∂unif E +
        ∫ u : Dir E, phG (cD (Module.finrank ℝ E)) (flow (pull (cD (Module.finrank ℝ E))) S (x, u)) ∂unif E) -
        (asol E S x + ∫ u : Dir E, phG (cD (Module.finrank ℝ E)) (x, u) ∂unif E) := by
  have ma := rem_memLp (hcD hD) hD 8 (La E) S
  have mb := rem_memLp (hcD hD) hD 6 (Lb E) S
  have mc := rem_memLp (hcD hD) hD 4 (Lc E) S
  have ta := taylor (hcD hD) hD 8 (La E) S0
  have tb := taylor (hcD hD) hD 6 (Lb E) S0
  have tc := taylor (hcD hD) hD 4 (Lc E) S0
  refine ⟨Av (ma.toLp _) + S ^ 2 • Av (mb.toLp _) + S ^ 4 • Av (mc.toLp _), ?_, ?_⟩
  · have na := (norm_Av (ma.toLp _)).trans ta
    have nb := (norm_Av (mb.toLp _)).trans tb
    have nc := (norm_Av (mc.toLp _)).trans tc
    have h2 : 0 ≤ S ^ 2 := by positivity
    have h4 : 0 ≤ S ^ 4 := by positivity
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h2, Real.norm_of_nonneg h4]
    have b1 := mul_le_mul_of_nonneg_left nb h2
    have c1 := mul_le_mul_of_nonneg_left nc h4
    refine (add_le_add (add_le_add na b1) c1).trans (le_of_eq ?_)
    simp only [der]; ring
  · filter_upwards [Lp.coeFn_add (Av (ma.toLp _) + S ^ 2 • Av (mb.toLp _)) (S ^ 4 • Av (mc.toLp _)),
      Lp.coeFn_add (Av (ma.toLp _)) (S ^ 2 • Av (mb.toLp _)), Lp.coeFn_smul (S ^ 2) (Av (mb.toLp _)),
      Lp.coeFn_smul (S ^ 4) (Av (mc.toLp _)), Av_ae ma, Av_ae mb, Av_ae mc] with x f1 f2 f3 f4 f5 f6 f7
    rw [f1, Pi.add_apply, f2, Pi.add_apply, f3, f4, Pi.smul_apply, Pi.smul_apply, f5, f6, f7, smul_eq_mul, smul_eq_mul]
    exact key hD S x

/-- If `d - P_S d = w`, then `⟨d, R - D⟩ = ⟨w, G⟩`, where `G` solves `G - P_S G = R - D`. This bounds the pairing by the norm of
the defect `w`, divided by the gap. -/
theorem pairing {S : ℝ} (hS : 0 < S) (k1 : lm E * S ^ 2 ≤ 1) (hg : ∀ h ∈ Hz E, ‖PP (flow_pres (hcD hD) hD S) h‖ ≤
    (1 - lm E * S ^ 2) * ‖h‖ ∧ PP (flow_pres (hcD hD) hD S) h ∈ Hz E) {d w : Lp ℝ 2 (stdGaussian E)}
    (h : d - PP (flow_pres (hcD hD) hD S) d = w) : lm E * S ^ 2 * |⟪d, gR E (hcD hD) hD⟫| ≤ ‖w‖ * ‖gR E (hcD hD) hD‖ := by
  have l0 : 0 < lm E := by
    have : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
    unfold lm; positivity
  have k0 : 0 < lm E * S ^ 2 := mul_pos l0 (pow_pos hS 2)
  obtain ⟨s1, s2⟩ := solve k0 k1 hg
  obtain ⟨G, hG, e⟩ := s1 _ (gR_mem (hcD hD) hD)
  have b := s2 G hG
  rw [e] at b
  have sy := PP_symm (flow_pres (hcD hD) hD S) (flow_flip_flow (pull_lip _) S) d G
  have e2 : ⟪d, gR E (hcD hD) hD⟫ = ⟪w, G⟫ := by rw [← e, inner_sub_right, ← sy, ← inner_sub_left, h]
  rw [e2]
  calc lm E * S ^ 2 * |⟪w, G⟫| ≤ lm E * S ^ 2 * (‖w‖ * ‖G‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) k0.le
    _ = ‖w‖ * (lm E * S ^ 2 * ‖G‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b (norm_nonneg _)

/-- **`res:clean-series`.** Let `D ≥ 2`. There are `S₀ > 0` and `C` such that for every arc `0 < S ≤ S₀` the Poisson equation
`eq:poisson` of DKD on `N(0, I_D)` has a solution in `L²(π)`, and every solution gives the coefficient of `h²` in the bias of
`E|x|²/D` as `-1/(6(D-1)) + S²/(6(D-1)³(D+2)) + (2D²-13D-9) S⁴/(60(D-1)⁵(D+2)²)` with an error of at most `C S⁶`. -/
theorem clean_series : ∃ S₀ C : ℝ, 0 < S₀ ∧ ∀ S : ℝ, 0 < S → S ≤ S₀ →
    (∃ a : E → ℝ, Sol S (fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) a) ∧
    ∀ a : E → ℝ, Sol S (fun z : Phase E => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) a →
      |bias a - (-(1 / (6 * ((Module.finrank ℝ E : ℝ) - 1))) +
        S ^ 2 / (6 * ((Module.finrank ℝ E : ℝ) - 1) ^ 3 * ((Module.finrank ℝ E : ℝ) + 2)) +
        (2 * (Module.finrank ℝ E : ℝ) ^ 2 - 13 * (Module.finrank ℝ E : ℝ) - 9) * S ^ 4 /
          (60 * ((Module.finrank ℝ E : ℝ) - 1) ^ 5 * ((Module.finrank ℝ E : ℝ) + 2) ^ 2))| ≤ C * S ^ 6 := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have l0 : 0 < lm E := by unfold lm; positivity
  have l1 : lm E ≤ 1 := by unfold lm; rw [div_le_one (by positivity)]; linarith
  obtain ⟨S₀, p0, p1, -, hg⟩ := gap (hcD hD) hD
  have S1 : S₀ ≤ 1 := p1.trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = nm E (der E 8 (La E)) + nm E (der E 6 (Lb E)) + nm E (der E 4 (Lc E)) := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = gR E (hcD hD) hD := ⟨_, rfl⟩
  refine ⟨S₀ / 2, K * ‖g‖ / (lm E * Module.finrank ℝ E), by linarith, fun S hS hS2 => ?_⟩
  have hS3 : S ∈ Ioo 0 S₀ := ⟨hS, by linarith⟩
  have k1 : lm E * S ^ 2 ≤ 1 := by
    have := mul_le_mul l1 (pow_le_one₀ hS.le (hS3.2.le.trans S1) (n := 2)) (sq_nonneg S) zero_le_one
    linarith
  constructor
  · obtain ⟨a, ha, h⟩ := exists_sol (hcD hD) hD S1 hg hS3
    refine ⟨a, ?_⟩
    rw [phiD_eq hD]
    exact ⟨Lp.memLp a, Hz_mean ha, by rw [fld_eq hD]; exact h⟩
  · intro a h
    rw [phiD_eq hD] at h
    have heq := h.eq
    rw [fld_eq hD] at heq
    obtain ⟨w, nw, hw⟩ := defect_bound (E := E) hD hS.le
    rw [← hK] at nw
    have m := flow_pres (hcD hD) hD S (E := E)
    have mA := asol_memLp (E := E) S
    have hd : (h.lp.toLp a - mA.toLp (asol E S)) - PP m (h.lp.toLp a - mA.toLp (asol E S)) = w := by
      rw [map_sub]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (h.lp.toLp a - mA.toLp (asol E S)) (PP m (h.lp.toLp a) - PP m (mA.toLp (asol E S))),
        Lp.coeFn_sub (h.lp.toLp a) (mA.toLp (asol E S)), Lp.coeFn_sub (PP m (h.lp.toLp a)) (PP m (mA.toLp (asol E S))),
        h.lp.coeFn_toLp, mA.coeFn_toLp, PP_ae m h.lp, PP_ae m mA, hw, heq] with x f1 f2 f3 f4 f5 f6 f7 f8 f9
      rw [f1, Pi.sub_apply, f2, f3, Pi.sub_apply, Pi.sub_apply, f4, f5, f6, f7, f8]
      linear_combination f9
    have pr := pairing hD hS k1 (hg S ⟨hS.le, hS3.2.le⟩) hd
    rw [← hgd] at pr
    have ip : ⟪h.lp.toLp a - mA.toLp (asol E S), g⟫ = Module.finrank ℝ E * (bias a - series (Module.finrank ℝ E) S) := by
      have mg := gR_memLp (hcD hD) hD (E := E)
      have i1 : Integrable (fun x : E => a x * (‖x‖ ^ 2 - Module.finrank ℝ E)) (stdGaussian E) := h.lp.integrable_mul mg
      have i2 : Integrable (fun x : E => asol E S x * (‖x‖ ^ 2 - Module.finrank ℝ E)) (stdGaussian E) := mA.integrable_mul mg
      rw [mul_sub, ← asol_pair hD, bias, mul_div_cancel₀ _ D0.ne', ← integral_sub i1 i2, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (h.lp.toLp a) (mA.toLp (asol E S)), h.lp.coeFn_toLp, mA.coeFn_toLp,
        (gR_memLp (hcD hD) hD (E := E)).coeFn_toLp] with x f1 f2 f3 f4
      rw [f1, Pi.sub_apply, f2, f3, hgd, gR, f4]
      simp; ring
    rw [ip, abs_mul, abs_of_pos D0] at pr
    have fin : lm E * S ^ 2 * (Module.finrank ℝ E * |bias a - series (Module.finrank ℝ E) S|) ≤
        lm E * S ^ 2 * (K * ‖g‖ / lm E * S ^ 6) := by
      refine pr.trans ((mul_le_mul_of_nonneg_right nw (norm_nonneg _)).trans (le_of_eq ?_))
      field_simp
    have fin2 := le_of_mul_le_mul_left fin (mul_pos l0 (pow_pos hS 2))
    change |bias a - series (Module.finrank ℝ E) S| ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos l0 D0)]
    rw [div_mul_eq_mul_div, le_div_iff₀ l0] at fin2
    linarith

end approx

end RTS.CleanSeries
