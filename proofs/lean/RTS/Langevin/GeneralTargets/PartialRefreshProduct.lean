import RTS.Langevin.GeneralTargets.PartialRefreshLangevin
import RTS.Langevin.GeneralTargets.LangevinEachCoordinate
/-!
# Partial refreshes, every single coordinate of a product target (paper: `thm:langevin-general`)

`coord` is the symmetry argument of `GelProd.coord` for a general pair of chains. `product_langevin` is the theorem `GelMany.product_langevin` for the
ray tracer with partial refreshes. Every coordinate follows its own one-dimensional Langevin equation, which is driven by the coordinate of
`c₁ W₁ + c₂ W₂`. `equi_langevin` puts all objects together in equilibrium, so it shows that the hypotheses can hold.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelPrProd
open Sampler GelScore GelRef GelRay GelRun GelProd GelCoord GelOde GelBm GelLang GelMany GelPrLang NearFlow
open GelMain (start start_meas)
open GelPrRay (rayP refP rayP_meas refP_meas)
open GelPrRun (csb)
open GelPrOne (c2)
open CostSequential (draws)
open GrowRuns (run)
open Existence (rotD rotS nrm_rot)

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {U : E → ℝ} {M γ h σ ν c₁ c₂ : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **A step with a refresh commutes with the isometries that commute with the score.** -/
theorem rayP_rot (g : E ≃ₗᵢ[ℝ] E) (hs : ∀ x, s (g x) = g (s x)) (z : Phase E) (ω : E × E) :
    rayP s h σ ν (rotS g z) (Prod.map g g ω) = rotS g (rayP s h σ ν z ω) := by
  have r := ray_rot (h := h) (σ := σ) g hs z ω.1
  have e : ((rotS g (ray s h σ z ω.1)).2 : E) + ν • g ω.2 = g (((ray s h σ z ω.1).2 : E) + ν • ω.2) := by simp [rotS, rotD]
  rw [rayP, Prod.map_fst, Prod.map_snd, r, e]
  exact Prod.ext rfl (nrm_rot g _ _)

variable [FiniteDimensional ℝ E]

theorem refP_rot (g : E ≃ₗᵢ[ℝ] E) (H : Fld s M) (hs : ∀ x, s (g x) = g (s x)) (w ω : E × E) :
    refP s γ h c₁ c₂ (rotV g w) (Prod.map g g ω) = rotV g (refP s γ h c₁ c₂ w ω) := by
  have e : c₁ • g ω.1 + c₂ • g ω.2 = g (c₁ • ω.1 + c₂ • ω.2) := by simp
  rw [refP, Prod.map_fst, Prod.map_snd, e, ref_rot g H hs]; rfl

variable [MeasurableSpace E] [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ] {F : Phase E → Ξ → Phase E} {G : E × E → Ξ → E × E} {η : Measure Ξ}
  [IsProbabilityMeasure η]

/-- **Every single coordinate, for a general pair of chains.** `B` is a bound for the average over the coordinates. If the exchange of any two vectors of
the orthonormal basis `b` commutes with both chains and keeps the laws of the start and of the noise, then `B` is a bound for every coordinate. -/
theorem coord (mF : Measurable fun q : Phase E × Ξ => F q.1 q.2) (mG : Measurable fun q : (E × E) × Ξ => G q.1 q.2) (hD : 1 ≤ Module.finrank ℝ E)
    {μ : Measure (Phase E)} [SFinite μ] {B : ℝ≥0∞} (n : ℕ)
    (bd : ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run F q.1 ω n) (run G (start q) ω n)) ∂draws η ∂μ.prod (stdGaussian E) ≤ B)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (sym : ∀ i j, ∃ (g : E ≃ₗᵢ[ℝ] E) (A : Ξ → Ξ), g (b i) = b j ∧ MeasurePreserving A η η ∧ (∀ z ω, F (rotS g z) (A ω) = rotS g (F z ω)) ∧
      (∀ w ω, G (rotV g w) (A ω) = rotV g (G w ω)) ∧ μ.map (rotS g) = μ) (i : ι) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (coo (b i) (run F q.1 ω n) (run G (start q) ω n)) ∂draws η ∂μ.prod (stdGaussian E) ≤ B := by
  have c : Fintype.card ι = Module.finrank ℝ E := (Module.finrank_eq_card_basis b.toBasis).symm
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have m : ∀ e : E, Measurable fun q : (Phase E × E) × (ℕ → Ξ) => ENNReal.ofReal (coo e (run F q.1.1 q.2 n) (run G (start q.1) q.2 n)) := fun e => by
    have a := (run_joint mF n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable fun q : (Phase E × E) × (ℕ → Ξ) => (q.1.1, q.2))
    have b := (run_joint mG n).comp ((start_meas.comp measurable_fst).prodMk measurable_snd :
      Measurable fun q : (Phase E × E) × (ℕ → Ξ) => (start q.1, q.2))
    have c : Measurable fun q : Phase E × (E × E) => coo e q.1 q.2 := by unfold coo; fun_prop
    exact (c.comp (a.prodMk b)).ennreal_ofReal
  obtain ⟨J, hJ⟩ : ∃ J : E → ℝ≥0∞, J = fun e =>
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (coo e (run F q.1 ω n) (run G (start q) ω n)) ∂draws η ∂μ.prod (stdGaussian E) := ⟨_, rfl⟩
  have e0 : ∀ e, J e = ∫⁻ q, ENNReal.ofReal (coo e (run F q.1.1 q.2 n) (run G (start q.1) q.2 n)) ∂(μ.prod (stdGaussian E)).prod (draws η) :=
    fun e => by rw [hJ]; exact (lintegral_prod _ (m e).aemeasurable).symm
  have e1 : ∀ j ∈ Finset.univ, J (b j) = J (b i) := fun j _ => by
    obtain ⟨g, A, g1, hA, g2, g3, g4⟩ := sym i j
    have mg : Measurable g := g.continuous.measurable
    have ms : Measurable (rotS g : Phase E → Phase E) := (mg.comp measurable_fst).prodMk ((RadiusPolar.rotD_meas g).comp measurable_snd)
    have dA : MeasurePreserving (fun (ω : ℕ → Ξ) k => A (ω k)) (draws η) (draws η) := by
      refine ⟨measurable_pi_iff.mpr fun k => hA.measurable.comp (measurable_pi_apply k), ?_⟩
      rw [draws, infinitePi_map_pi (fun _ => η) (f := fun _ => A) fun _ => hA.measurable, hA.map_eq]
    have Q := ((⟨ms, g4⟩ : MeasurePreserving (rotS g) μ μ).prod (⟨mg, stdGaussian_map g⟩ : MeasurePreserving g (stdGaussian E) (stdGaussian E))).prod dA
    rw [← g1, e0, e0, ← Q.lintegral_comp (m (g (b i)))]
    refine lintegral_congr fun q => ?_
    have a : run F (rotS g q.1.1) (fun k => A (q.2 k)) n = rotS g (run F q.1.1 q.2 n) := run_comm (A := rotS g) (B := A) g2 _ _ n
    have b' : run G (rotV g (start q.1)) (fun k => A (q.2 k)) n = rotV g (run G (start q.1) q.2 n) := run_comm (A := rotV g) (B := A) g3 _ _ n
    have c' : start (rotS g q.1.1, g q.1.2) = rotV g (start q.1) := by simp [start, rotS, rotV, rotD]
    simp only [Prod.map_apply, Prod.map_fst, Prod.map_snd]
    rw [a, show start (Prod.map (rotS g) g q.1) = rotV g (start q.1) from c', b', coo_rot]
  have e2 : ∑ j, J (b j) ≤ ENNReal.ofReal dd * B := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right bd _)
    have mi : ∀ j ∈ Finset.univ, Measurable fun q : Phase E × E => ∫⁻ ω, ENNReal.ofReal (coo (b j) (run F q.1 ω n) (run G (start q) ω n)) ∂draws η :=
      fun j _ => (m (b j)).lintegral_prod_right'
    have mq : ∀ (e : E) (q : Phase E × E), Measurable fun ω : ℕ → Ξ => ENNReal.ofReal (coo e (run F q.1 ω n) (run G (start q) ω n)) := fun e q => by
      have := (m e).comp (measurable_const.prodMk measurable_id : Measurable fun ω : ℕ → Ξ => (q, ω))
      simpa only [Function.comp_def] using this
    rw [hJ, ← lintegral_finsetSum _ mi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun q => ?_
    rw [← lintegral_finsetSum _ fun j _ => mq (b j) q, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun ω => coo_sum D0 b _ _
  rw [Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_univ, c, nsmul_eq_mul, ← ENNReal.ofReal_natCast] at e2
  have r := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr D0).ne' ENNReal.ofReal_ne_top).mp e2
  rw [hJ] at r
  exact r

/-- **The bound in equilibrium.** For every target with a Lipschitz score there are two independent Brownian motions and solutions `y` of the Langevin
equation from all starts such that the ray tracer with refreshes, which starts with the law `π ⊗ Unif`, differs from the solution by at most
`C (1/D + h²)` in the mean square per coordinate, for all `0 < h ≤ 1` and all `n h ≤ T`. -/
theorem equi_langevin (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W₁ W₂ : Ω → ℝ → E) (y : Phase E × E → Ω → ℝ → E × E), IsProbabilityMeasure P ∧ BM2 W₁ W₂ P ∧
      (∀ q ω, Sol s γ √(2 * γ) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = start q) ∧
        ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ), 0 < h → h ≤ 1 → n * h ≤ T₀ →
          ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / dd)) q.1 (nz2 h (W₁ ω) (W₂ ω)) n)
            (y q ω (n * h))) ∂P ∂((law U).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (cP M γ T₀ * (1 / dd + h ^ 2)) := by
  haveI := T.prob
  obtain ⟨Ω, i, P, W₁, W₂, y, hP, H, hy, -⟩ := exists_langevin T γ c₁ c₂
  refine ⟨Ω, i, P, W₁, W₂, y, hP, H, hy, fun h n T₀ h0 h1 hn => ?_⟩
  have r := GelPrLang.langevin T hD g0 hc₁ hc₂ hs H h0 h1 hn (κ := 1) (μ := (law U).prod (unif E)) (by rw [one_smul]) hy
  rwa [one_mul] at r

end general

variable {k : ℕ} {l s₁ : ℝ → ℝ} {M γ h c₁ c₂ : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₁ W₂ : Ω → ℝ → Rn k}

/-- **Every coordinate of the ray tracer with partial refreshes follows its own one-dimensional Langevin equation.** The target is the product
`∏ e^{-l(x_i)}`, and the law `μ` of the start does not change when the coordinates are permuted. The bound holds for every single coordinate `i`, and
`C = cP M γ T` depends only on the one-dimensional score, on `γ` and on the time `T`. -/
theorem product_langevin [IsProbabilityMeasure P] (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    (H : BM2 W₁ W₂ P) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) {κ : ℝ≥0∞} {μ : Measure (Phase (Rn k))} [SFinite μ]
    (hμ : μ ≤ κ • (law (sumU l)).prod (unif (Rn k))) (sym : ∀ σ, μ.map (rotS (perm σ)) = μ) {y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k}
    (hy : ∀ q ω, Sol (lift s₁) γ √(2 * γ) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = start q)
    (i : Fin k) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (
        ((run (rayP (lift s₁) h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / k)) q.1 (nz2 h (W₁ ω) (W₂ ω)) n).1 i - (y q ω (n * h)).1 i) ^ 2 +
        (√k * ((run (rayP (lift s₁) h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / k)) q.1 (nz2 h (W₁ ω) (W₂ ω)) n).2 : Rn k) i -
          (y q ω (n * h)).2 i) ^ 2) ∂P ∂μ.prod (stdGaussian (Rn k)) ≤ κ * ENNReal.ofReal (cP M γ T₀ * (1 / k + h ^ 2)) := by
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have fr : Module.finrank ℝ (Rn k) = k := finrank_euclideanSpace_fin
  have TT := prodTar (k := k) T
  obtain ⟨R, hR⟩ : ∃ R, R = rayP (lift s₁ : Rn k → Rn k) h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / k) := ⟨_, rfl⟩
  have mR : Measurable fun q : Phase (Rn k) × (Rn k × Rn k) => R q.1 q.2 := by rw [hR]; exact rayP_meas TT.cont
  have mV := refP_meas (γ := γ) (h := h) (c₁ := c₁) (c₂ := c₂) TT.fld
  rw [← hR]
  obtain ⟨st, hst⟩ : ∃ st : Phase (Rn k) × Rn k → ℝ × ℝ, st = fun q => (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Phase (Rn k) × Rn k → Ω → ℝ≥0∞, F = fun q ω =>
    ENNReal.ofReal (((run R q.1 (nz2 h (W₁ ω) (W₂ ω)) n).1 i - (y q ω (n * h)).1 i) ^ 2 +
      (√k * ((run R q.1 (nz2 h (W₁ ω) (W₂ ω)) n).2 : Rn k) i - (y q ω (n * h)).2 i) ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Phase (Rn k) × Rn k → (ℕ → Rn k × Rn k) → ℝ≥0∞, G = fun q ω =>
    ENNReal.ofReal (coo (EuclideanSpace.basisFun (Fin k) ℝ i) (run R q.1 ω n) (run (refP (lift s₁) γ h c₁ c₂) (start q) ω n)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Phase (Rn k) × Rn k → Ω → ℝ≥0∞, K = fun q ω => ENNReal.ofReal (‖(((y q ω (n * h)).1 i, (y q ω (n * h)).2 i) : ℝ × ℝ) -
    run (ref s₁ γ h) (st q) (nz h fun t => (c₁ • W₁ ω t + c₂ • W₂ ω t) i) n‖ ^ 2) := ⟨_, rfl⟩
  have a1 : ∫⁻ q, ∫⁻ ω, G q ω ∂draws ((stdGaussian (Rn k)).prod (stdGaussian (Rn k))) ∂μ.prod (stdGaussian (Rn k)) ≤
      κ * ENNReal.ofReal (csb (c2 (lam M γ)) M T₀ * (1 / k + h ^ 2)) := by
    have b := GelPrRay.main TT (by rw [fr]; exact hk) g0 h0 h1 hc₁ hs hn hμ
    rw [fr, nu_eq hc₂ _ k0.le, ← hR] at b
    rw [hG]
    refine coord mR mV (by rw [fr]; omega) n b (EuclideanSpace.basisFun (Fin k) ℝ) (fun i j => ?_) i
    have hg := perm_lift (k := k) (Equiv.swap i j) s₁
    have mg : MeasurePreserving (perm (Equiv.swap i j)) (stdGaussian (Rn k)) (stdGaussian (Rn k)) :=
      ⟨(perm (Equiv.swap i j)).continuous.measurable, stdGaussian_map _⟩
    exact ⟨perm (Equiv.swap i j), Prod.map (perm (Equiv.swap i j)) (perm (Equiv.swap i j)), perm_basis i j, mg.prod mg,
      by rw [hR]; exact rayP_rot _ hg, refP_rot _ TT.fld hg, sym _⟩
  have sd := start_coord T hk hμ i
  rw [← hst] at sd
  have a2 : ∫⁻ q, ∫⁻ ω, K q ω ∂P ∂μ.prod (stdGaussian (Rn k)) ≤ κ * ENNReal.ofReal (cS M γ T₀ * (h ^ 2 * 1)) := by
    have r := chain_sde (E := ℝ) T (by simp) g0 (bm_coord (H.comb hs) i) h0 h1 hn sd.1 sd.2 (y := fun q ω t => ((y q ω t).1 i, (y q ω t).2 i))
      fun q ω => ⟨sol_coord T.cont (hy q ω).1 i, by rw [(hy q ω).2, hst]; simp [start]⟩
    rw [Module.finrank_self, Nat.cast_one] at r
    rw [hK]; exact r
  have mG : Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k × Rn k) => G p.1 p.2 := by
    have a := (run_joint mR n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k × Rn k) => (p.1.1, p.2))
    have b := (run_joint mV n).comp ((start_meas.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k × Rn k) => (start p.1, p.2))
    have c : Measurable fun q : Phase (Rn k) × (Rn k × Rn k) => coo (EuclideanSpace.basisFun (Fin k) ℝ i) q.1 q.2 := by unfold coo; fun_prop
    rw [hG]; exact (c.comp (a.prodMk b)).ennreal_ofReal
  have cb : ∀ (z : Phase (Rn k)) (w : Rn k × Rn k), coo (EuclideanSpace.basisFun (Fin k) ℝ i) z w =
      (z.1 i - w.1 i) ^ 2 + (√k * (z.2 : Rn k) i - w.2 i) ^ 2 := fun z w => by
    rw [coo, fr]; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  have pt : ∀ q ω, F q ω ≤ ENNReal.ofReal 2 * G q (nz2 h (W₁ ω) (W₂ ω)) + ENNReal.ofReal 4 * K q ω := fun q ω => by
    have r := run_coord (γ := γ) (h := h) T (start q) (nz h fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) i n
    have e : ((start q).1 i, (start q).2 i) = st q := by rw [hst]; simp [start]
    rw [e, nz_coord] at r
    rw [hF, hG, hK]
    simp only [run_refP, nz_comb]
    rw [← r, cb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_tri _ _ _ _ _ _)
  have r := two_int (ρ := μ.prod (stdGaussian (Rn k))) (H.nz_law h0) mG ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top pt
  have n1 := csb_nonneg M0.le T0 γ
  have n2 := cS_nonneg (γ := γ) M0.le T0
  have f := r.trans (add_le_add (mul_le_mul_right a1 _) (mul_le_mul_right a2 _))
  rw [hF] at f
  refine f.trans ?_
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal 4), ← mul_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
  have p : 0 ≤ 4 * cS M γ T₀ * (1 / k) := by positivity
  rw [cP]; linarith

end RTS.GelPrProd
