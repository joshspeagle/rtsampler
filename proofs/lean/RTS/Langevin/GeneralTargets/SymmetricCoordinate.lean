import RTS.Langevin.GeneralTargets.RayTracerFollowsReference
import RTS.HighDim.ExactGradients.PolarLaws
/-!
# One coordinate of a symmetric target (paper: `thm:langevin-general`)

`GelMain.main` bounds the average over the coordinates of the squared distance. If the target and the start do not change when two
coordinates are exchanged, all coordinates have the same mean, so the bound holds for every single coordinate (`coord`). The reason is that
both chains commute with every linear isometry `g` that commutes with the score (`ray_rot`, `ref_rot`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelProd
open Sampler GelScore GelRay GelRef GelRun GelMain NearFlow GrowRuns
open CostSequential (draws)
open Existence (rotD rotS KK_rot)

section equi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ h σ t : ℝ} (g : E ≃ₗᵢ[ℝ] E)

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- An isometry acts on the position and on the velocity. -/
def rotV (w : E × E) : E × E := (g w.1, g w.2)

theorem ray_rot (hs : ∀ x, s (g x) = g (s x)) (z : Phase E) (ζ : E) : ray s h σ (rotS g z) (g ζ) = rotS g (ray s h σ z ζ) := by
  have m : mid h (rotS g z) = g (mid h z) := by simp [mid, rotS, rotD]
  have k : (h * √dd) • ((dd - 1)⁻¹ • (s (mid h (rotS g z)) + σ • g ζ)) = g ((h * √dd) • ((dd - 1)⁻¹ • (s (mid h z) + σ • ζ))) := by
    rw [m, hs]; simp
  have r : (rotS g z).2 = rotD g z.2 := rfl
  rw [ray_eq, ray_eq, k, m, r, KK_rot]
  simp [rotS, rotD]

variable [FiniteDimensional ℝ E]

theorem fl_rot (H : Fld s M) (hs : ∀ x, s (g x) = g (s x)) (w : E × E) : fl s t (rotV g w) = rotV g (fl s t w) := by
  have d : ∀ t, HasDerivAt (fun t => rotV g (fl s t w)) (ham s (rotV g (fl s t w))) t := fun t => by
    have L := g.toContinuousLinearEquiv.toContinuousLinearMap
    have d1 := (g.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := (fl s t w).1)).comp_hasDerivAt t (fl_pos H w t)
    have d2 := (g.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := (fl s t w).2)).comp_hasDerivAt t (fl_vel H w t)
    refine (d1.prodMk d2).congr_deriv ?_
    simp only [ham, rotV, hs]; rfl
  have := fl_unique H (y := fun t => rotV g (fl s t w)) d t
  simp only [fl_zero H] at this
  exact this.symm

theorem ref_rot (H : Fld s M) (hs : ∀ x, s (g x) = g (s x)) (w : E × E) (ζ : E) : ref s γ h (rotV g w) (g ζ) = rotV g (ref s γ h w ζ) := by
  have e : ∀ c r : ℝ, ((rotV g (fl s (h / 2) w)).1, c • (rotV g (fl s (h / 2) w)).2 + r • g ζ) =
      rotV g ((fl s (h / 2) w).1, c • (fl s (h / 2) w).2 + r • ζ) := fun c r => by simp [rotV]
  rw [ref, ref, fl_rot g H hs, e, fl_rot g H hs]

end equi

theorem run_comm {Z W : Type*} {F : Z → W → Z} {A : Z → Z} {B : W → W} (hF : ∀ z w, F (A z) (B w) = A (F z w)) (z : Z) (ω : ℕ → W) (n : ℕ) :
    run F (A z) (fun k => B (ω k)) n = A (run F z ω n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change F (run F (A z) (fun k => B (ω k)) n) (B (ω n)) = A (F (run F z ω n) (ω n))
    rw [ih, hF]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem draws_rot (g : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (fun (ω : ℕ → E) k => g (ω k)) (draws (stdGaussian E)) (draws (stdGaussian E)) := by
  have mg : Measurable g := g.continuous.measurable
  refine ⟨measurable_pi_iff.mpr fun k => mg.comp (measurable_pi_apply k), ?_⟩
  rw [draws, infinitePi_map_pi (fun _ => stdGaussian E) (f := fun _ => g) fun _ => mg, stdGaussian_map g]

/-- The squared distance of the two chains in the direction `e`. -/
noncomputable def coo (e : E) (z : Phase E) (w : E × E) : ℝ := ⟪z.1 - w.1, e⟫ ^ 2 + ⟪√dd • (z.2 : E) - w.2, e⟫ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coo_rot (g : E ≃ₗᵢ[ℝ] E) (e : E) (z : Phase E) (w : E × E) : coo (g e) (rotS g z) (rotV g w) = coo e z w := by
  have h1 : (rotS g z).1 - (rotV g w).1 = g (z.1 - w.1) := by simp [rotS, rotV]
  have h2 : √dd • ((rotS g z).2 : E) - (rotV g w).2 = g (√dd • (z.2 : E) - w.2) := by simp [rotS, rotV, rotD]
  rw [coo, coo, h1, h2, g.inner_map_map, g.inner_map_map]

/-- The mean of `coo` after `n` steps. -/
noncomputable def J (s : E → E) (γ h : ℝ) (μ : Measure (Phase E)) (n : ℕ) (e : E) : ℝ≥0∞ :=
  ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (coo e (run (ray s h √(2 * γ / h)) q.1 ω n) (run (ref s γ h) (start q) ω n)) ∂draws (stdGaussian E)
    ∂μ.prod (stdGaussian E)

theorem coo_meas (H : Fld s M) (n : ℕ) (e : E) : Measurable fun q : (Phase E × E) × (ℕ → E) =>
    ENNReal.ofReal (coo e (run (ray s h √(2 * γ / h)) q.1.1 q.2 n) (run (ref s γ h) (start q.1) q.2 n)) := by
  have a := (run_joint (ray_meas H.C1.continuous h √(2 * γ / h)) n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
    Measurable fun q : (Phase E × E) × (ℕ → E) => (q.1.1, q.2))
  have b := (run_joint (ref_cont H γ h).measurable n).comp ((start_meas.comp measurable_fst).prodMk measurable_snd :
    Measurable fun q : (Phase E × E) × (ℕ → E) => (start q.1, q.2))
  have c : Measurable fun q : Phase E × (E × E) => coo e q.1 q.2 := by unfold coo; fun_prop
  exact (c.comp (a.prodMk b)).ennreal_ofReal

/-- **Symmetry.** An isometry that keeps the score and the law of the start maps one direction to another direction with the same mean. -/
theorem J_rot (H : Fld s M) {μ : Measure (Phase E)} [SFinite μ] (g : E ≃ₗᵢ[ℝ] E) (hs : ∀ x, s (g x) = g (s x)) (hμ : μ.map (rotS g) = μ)
    (n : ℕ) (e : E) : J s γ h μ n (g e) = J s γ h μ n e := by
  have mg : Measurable g := g.continuous.measurable
  have ms : Measurable (rotS g : Phase E → Phase E) := (mg.comp measurable_fst).prodMk ((RadiusPolar.rotD_meas g).comp measurable_snd)
  have P := ((⟨ms, hμ⟩ : MeasurePreserving (rotS g) μ μ).prod (⟨mg, stdGaussian_map g⟩ : MeasurePreserving g (stdGaussian E) (stdGaussian E))).prod
    (draws_rot g)
  have m := coo_meas (γ := γ) (h := h) H n
  have e1 : ∀ e, J s γ h μ n e = ∫⁻ q, ENNReal.ofReal (coo e (run (ray s h √(2 * γ / h)) q.1.1 q.2 n) (run (ref s γ h) (start q.1) q.2 n))
      ∂(μ.prod (stdGaussian E)).prod (draws (stdGaussian E)) := fun e => (lintegral_prod _ (m e).aemeasurable).symm
  rw [e1, e1, ← P.lintegral_comp (m (g e))]
  refine lintegral_congr fun q => ?_
  have a : run (ray s h √(2 * γ / h)) (rotS g q.1.1) (fun k => g (q.2 k)) n = rotS g (run (ray s h √(2 * γ / h)) q.1.1 q.2 n) :=
    run_comm (A := rotS g) (B := g) (ray_rot g hs) _ _ n
  have b : run (ref s γ h) (rotV g (start q.1)) (fun k => g (q.2 k)) n = rotV g (run (ref s γ h) (start q.1) q.2 n) :=
    run_comm (A := rotV g) (B := g) (ref_rot g H hs) _ _ n
  have c : GelMain.start (rotS g q.1.1, g q.1.2) = rotV g (GelMain.start q.1) := by simp [GelMain.start, rotS, rotV, rotD]
  simp only [Prod.map_apply, Prod.map_fst, Prod.map_snd]
  rw [a, show GelMain.start (Prod.map (rotS g) g q.1) = rotV g (GelMain.start q.1) from c, b, coo_rot]

theorem coo_meas' (H : Fld s M) (n : ℕ) (e : E) (q : Phase E × E) : Measurable fun ω : ℕ → E =>
    ENNReal.ofReal (coo e (run (ray s h √(2 * γ / h)) q.1 ω n) (run (ref s γ h) (start q) ω n)) := by
  have p : Measurable fun ω : ℕ → E => (q, ω) := measurable_const.prodMk measurable_id
  have := (coo_meas (γ := γ) (h := h) H n e).comp p
  simpa only [Function.comp_def] using this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The squared distances in the directions of an orthonormal basis add up to `D` times `gap`. -/
theorem coo_sum (D0 : 0 < dd) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (z : Phase E) (w : E × E) :
    ∑ j, ENNReal.ofReal (coo (b j) z w) = ENNReal.ofReal dd * ENNReal.ofReal (gap z w) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by unfold coo; positivity, ← ENNReal.ofReal_mul D0.le]
  congr 1
  simp only [coo, Finset.sum_add_distrib]
  rw [b.sum_sq_inner_left, b.sum_sq_inner_left, gap]; field_simp

theorem J_sum (H : Fld s M) (D0 : 0 < dd) {μ : Measure (Phase E)} [SFinite μ] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (n : ℕ) :
    ∑ j, J s γ h μ n (b j) = ENNReal.ofReal dd * ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) q.1 ω n)
      (run (ref s γ h) (start q) ω n)) ∂draws (stdGaussian E) ∂μ.prod (stdGaussian E) := by
  have mi : ∀ j ∈ Finset.univ, Measurable fun q : Phase E × E => ∫⁻ ω, ENNReal.ofReal (coo (b j) (run (ray s h √(2 * γ / h)) q.1 ω n)
      (run (ref s γ h) (start q) ω n)) ∂draws (stdGaussian E) := fun j _ => (coo_meas H n (b j)).lintegral_prod_right'
  simp only [J]
  rw [← lintegral_finsetSum _ mi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  rw [← lintegral_finsetSum _ fun j _ => coo_meas' H n (b j) q, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω => coo_sum D0 b _ _

/-- **Every single coordinate.** In the setting of `GelMain.main`, let the exchange of any two vectors of the orthonormal basis `b` keep the
score and the law of the start. Then the bound of the theorem holds for every coordinate, without the average over the coordinates. -/
theorem coord (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀)
    {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (sym : ∀ i j, ∃ g : E ≃ₗᵢ[ℝ] E, g (b i) = b j ∧ (∀ x, s (g x) = g (s x)) ∧ μ.map (rotS g) = μ) (i : ι) :
    J s γ h μ n (b i) ≤ κ * ENNReal.ofReal (cst M γ T₀ * (1 / dd + h ^ 2)) := by
  have c : Fintype.card ι = Module.finrank ℝ E := (Module.finrank_eq_card_basis b.toBasis).symm
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have e1 : ∀ j ∈ Finset.univ, J s γ h μ n (b j) = J s γ h μ n (b i) := fun j _ => by
    obtain ⟨g, g1, g2, g3⟩ := sym i j
    rw [← g1]; exact J_rot T.fld g g2 g3 n (b i)
  have f : ENNReal.ofReal dd * J s γ h μ n (b i) ≤ ENNReal.ofReal dd * (κ * ENNReal.ofReal (cst M γ T₀ * (1 / dd + h ^ 2))) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (main T hD g0 h0 h1 hn hμ) _)
    rw [← J_sum T.fld D0 b n, Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_univ, c, nsmul_eq_mul, ENNReal.ofReal_natCast]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr D0).ne' ENNReal.ofReal_ne_top).mp f

end RTS.GelProd
