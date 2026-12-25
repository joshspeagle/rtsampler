import RTS.HighDim.ExactGradients.LimitScalars
import RTS.HighDim.ExactGradients.GaussianHighDim
import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# The coordinate process of the refreshed chain in high dimension (paper: `thm:limit-chain`(ii), (iii))

`μ_i` are rotation-invariant stationary laws of the refreshed DKD chain on `N(0, I)` in dimension `D_i → ∞` whose scaled squared
radii converge to `R_c` in probability (`hyp:L`). `Ch` is the chain at the ends of the trajectories.

* `start_weak`: the first `k` coordinates converge in law to `N(0, R_c I_k)`.
* `process`: the process of the first `k` coordinates converges, in all finite-dimensional laws, to the autoregression
  `z' = cos Θ z + √R_c sin Θ ξ` in `ℝ^k` with `ξ ∼ N(0, I_k)`, that is to `k` independent scalar autoregressions.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusCoord

open Sampler RadialChain RadiusStep RadiusChain RadiusExact RadiusPolar RadiusMean RadiusTraj RadiusLimit RadiusGauss CoordProb
  CoordPath
  CoordWeak ProductStart

section single

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

theorem co_add (f : Fin k → V) (x y : V) : co f (x + y) = co f x + co f y := by
  unfold co
  rw [← WithLp.toLp_add]
  congr 1
  funext j
  simp [inner_add_right]

theorem co_smul (f : Fin k → V) (c : ℝ) (x : V) : co f (c • x) = c • co f x := by
  unfold co
  rw [← WithLp.toLp_smul]
  congr 1
  funext j
  simp [real_inner_smul_right]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The chain at the ends of the trajectories, with the refreshed direction `ζ/|ζ|` for a standard normal `ζ`. -/
noncomputable def Ch (e : Dir V) (ε : ℝ) (K : ℕ) (p : V × V) : V := (ray V ε K (p.1, dir e p.2)).1

theorem Ch_meas (e : Dir V) (ε : ℝ) (K : ℕ) : Measurable (Ch e ε K) :=
  measurable_fst.comp ((ray_measurable ε K).comp (measurable_fst.prodMk ((dir_meas e).comp measurable_snd)))

/-- The refreshed direction has the law `unif`. -/
theorem dir_prod [Nontrivial V] (e : Dir V) (μ : Measure V) [IsProbabilityMeasure μ] :
    (μ.prod (stdGaussian V)).map (fun p => (p.1, dir e p.2)) = μ.prod (unif V) := by
  have := Measure.map_prod_map μ (stdGaussian V) (measurable_id (α := V)) (dir_meas e)
  rw [Measure.map_id, dir_law] at this
  exact this.symm

/-- A stationary law of the kernel `ends` is stationary for `Ch`. -/
theorem Ch_stat [Nontrivial V] (e : Dir V) {ε : ℝ} {K : ℕ} {μ : Measure V} [IsProbabilityMeasure μ]
    (inv : (ends (ray V ε K)).Invariant μ) : Stat (Ch e ε K) (stdGaussian V) μ := by
  have h := push_of_invariant (ray_measurable (E := V) ε K) inv
  have m : Measurable fun p : V × V => (p.1, dir e p.2) := measurable_fst.prodMk ((dir_meas e).comp measurable_snd)
  have m' : Measurable fun p : V × Dir V => (ray V ε K p).1 := measurable_fst.comp (ray_measurable ε K)
  have k := Measure.map_map (μ := μ.prod (stdGaussian V)) m' m
  rw [dir_prod e μ, h] at k
  exact k.symm

/-- A rotation-invariant law is the law of `|x| ζ/|ζ|`. -/
theorem start_law [Nontrivial V] (e : Dir V) {μ : Measure V} [IsProbabilityMeasure μ] (rot : Rot μ) :
    (μ.prod (stdGaussian V)).map (fun p => ‖p.1‖ • (dir e p.2 : V)) = μ := by
  have m : Measurable fun p : V × V => (p.1, dir e p.2) := measurable_fst.prodMk ((dir_meas e).comp measurable_snd)
  have m' : Measurable fun p : V × Dir V => ‖p.1‖ • (p.2 : V) := spin_meas
  have k := Measure.map_map (μ := μ.prod (stdGaussian V)) m' m
  rw [dir_prod e μ] at k
  exact k.symm.trans (rot_spin rot)

theorem law_co {f : Fin k → V} (hf : Orthonormal ℝ f) : (stdGaussian V).map (co f) = stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  have pr : IsProbabilityMeasure ((stdGaussian V).map (rest f)) :=
    (Measure.isProbabilityMeasure_map_iff (rest_meas f).aemeasurable).mpr inferInstance
  have := congrArg (Measure.map Prod.fst) (split hf)
  rwa [Measure.map_map measurable_fst ((co_meas f).prodMk (rest_meas f)), Measure.map_fst_prod, measure_univ, one_smul] at this

end single

/-- The limit chain. -/
noncomputable def AR (k : ℕ) (ρ β : ℝ) (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ρ • p.1 + β • p.2

theorem AR_meas (k : ℕ) (ρ β : ℝ) : Measurable (AR k ρ β) := by unfold AR; fun_prop

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] {μ : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (μ i)] {R h : ℝ} {k : ℕ}

/-- `co f ζ` is bounded in probability. -/
theorem co_tight {f : ∀ i, Fin k → E i} (hf : ∀ i, Orthonormal ℝ (f i)) :
    Tight atTop (fun i => stdGaussian (E i)) fun i g => co (f i) g := by
  have h : Tight atTop (fun i => stdGaussian (E i)) fun i g => ∑ j, |⟪f i j, g⟫| :=
    tight_sum _ fun j _ => tight_norm.mpr (gauss_tight (e := fun i => f i j) fun i => (hf i).1 j)
  refine h.of_le (.of_forall fun i g => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun j _ => abs_nonneg _)
  rw [co_sq]
  calc ∑ j, ⟪f i j, g⟫ ^ 2 = ∑ j, |⟪f i j, g⟫| * |⟪f i j, g⟫| := Finset.sum_congr rfl fun j _ => by rw [← sq, sq_abs]
    _ ≤ ∑ j, |⟪f i j, g⟫| * ∑ j, |⟪f i j, g⟫| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => |⟪f i j, g⟫|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sq]

/-- `c / |ζ|` for a scale `c` with `c²/D → a`. -/
theorem scale_small {P : ∀ i, Measure (E i × E i)} [∀ i, IsProbabilityMeasure (P i)] {c : ∀ i, E i × E i → ℝ} {a : ℝ}
    (hc0 : ∀ i z, 0 ≤ c i z) (hc : Small atTop P fun i z => c i z ^ 2 / Module.finrank ℝ (E i) - a)
    (hg : Small atTop P fun i z => ‖z.2‖ ^ 2 / Module.finrank ℝ (E i) - 1) :
    Small atTop P fun i z => c i z * ‖z.2‖⁻¹ - √a := by
  have cc : ContinuousAt (fun q : ℝ × ℝ => √(q.1 / q.2)) (a, 1) :=
    continuous_sqrt.continuousAt.comp (continuousAt_fst.div continuousAt_snd one_ne_zero)
  have r : Small atTop P fun i z => (c i z ^ 2 / Module.finrank ℝ (E i), ‖z.2‖ ^ 2 / Module.finrank ℝ (E i)) - (a, (1 : ℝ)) :=
    (small_prod hc hg).of_le (.of_forall fun i z => le_rfl)
  refine (r.cont cc).of_le (.of_forall fun i z => le_of_eq ?_)
  have D0 : (Module.finrank ℝ (E i) : ℝ) ≠ 0 := by linarith [dim_pos (E i)]
  simp only [div_one]
  rw [div_div_div_cancel_right₀ D0, sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), sqrt_sq (hc0 i z), div_eq_mul_inv]

theorem map_fst (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ℕ) :
    ((μ i).prod (stdGaussian (E i))).map Prod.fst = μ i := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem map_snd (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ℕ) :
    ((μ i).prod (stdGaussian (E i))).map Prod.snd = stdGaussian (E i) := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

theorem fst_rad (c : Conc μ R) :
    Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.1‖ ^ 2 / Module.finrank ℝ (E i) - R :=
  Small.comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i => (Prod.fst : E i × E i → E i)) c.rad
    (fun i => measurable_fst) (.of_forall (map_fst μ))

theorem snd_norm (dim : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop) :
    Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.2‖ ^ 2 / Module.finrank ℝ (E i) - 1 :=
  Small.comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i => (Prod.snd : E i × E i → E i))
      (gauss_norm (E := E) dim)
    (fun i => measurable_snd) (.of_forall (map_snd μ))

theorem snd_ne : ∀ i, ∀ᵐ z ∂(μ i).prod (stdGaussian (E i)), z.2 ≠ 0 := fun i => by
  have h := Existence.gauss_point (E := E i) 0
  rw [← map_snd μ i] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

theorem snd_co {f : ∀ i, Fin k → E i} (hf : ∀ i, Orthonormal ℝ (f i)) :
    Tight atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => co (f i) z.2 :=
  Tight.comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i => (Prod.snd : E i × E i → E i)) (co_tight hf)
    (fun i => measurable_snd) (.of_forall (map_snd μ))

/-- The start is `√R ζ` up to a small error. -/
theorem start_small' (c : Conc μ R) (e : ∀ i, Dir (E i)) {f : ∀ i, Fin k → E i} (hf : ∀ i, Orthonormal ℝ (f i)) :
    Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
        co (f i) (‖z.1‖ • (dir (e i) z.2 : E i)) - √R • co (f i) z.2 := by
  have r1 := fst_rad c
  have r2 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.2‖ ^ 2 / Module.finrank ℝ (E i) - 1 :=
      snd_norm c.dim
  have s : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.1‖ * ‖z.2‖⁻¹ - √R :=
    scale_small (P := fun i => (μ i).prod (stdGaussian (E i))) (c := fun i z => ‖z.1‖) (a := R) (fun i z => norm_nonneg _) r1 r2
  have m := small_norm.mp (s.mul (Z := fun i z => ‖(‖z.1‖ * ‖z.2‖⁻¹ - √R) • co (f i) z.2‖) (snd_co hf)
    (.of_forall fun i z => by rw [norm_norm, norm_smul]))
  refine small_congr m (.of_forall fun i => ?_)
  filter_upwards [snd_ne (μ := μ) i] with z hz
  rw [dir_of _ hz, smul_smul, co_smul, sub_smul]

/-- The coordinates of a stationary state are bounded in probability. -/
theorem state_tight (c : Conc μ R) (rot : ∀ i, Rot (μ i)) (e : ∀ i, Dir (E i)) {f : ∀ i, Fin k → E i}
    (hf : ∀ i, Orthonormal ℝ (f i)) : Tight atTop μ fun i x => co (f i) x := by
  have t := (start_small' c e hf).tight.add (P := fun i => (μ i).prod (stdGaussian (E i)))
    (Y := fun i z => √R • co (f i) z.2) ?_
  · refine tight_map (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i z => ‖z.1‖ • (dir (e i) z.2 : E i)) (fun i => ?_)
      (fun i => start_law (e i) (rot i)) (fun i => (co_meas (f i)).norm) (by simpa using t)
    exact spin_meas.comp (measurable_fst.prodMk ((dir_meas (e i)).comp measurable_snd))
  · refine tight_norm.mp (((snd_co (μ := μ) hf |> tight_norm.mpr).const_mul √R).of_le (.of_forall fun i z => ?_))
    rw [norm_norm, norm_smul, norm_mul, norm_norm]

/-- **`thm:limit-chain`(ii), convergence in law.** -/
theorem start_weak (c : Conc μ R) (rot : ∀ i, Rot (μ i)) (e : ∀ i, Dir (E i)) {f : ∀ i, Fin k → E i}
    (hf : ∀ i, Orthonormal ℝ (f i)) :
    Weak atTop μ (fun i => co (f i)) ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √R • t) := by
  intro φ B L hB L0 hL
  have mφ : Measurable φ :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ L0]; exact hL x y).continuous.measurable
  have mT : ∀ i, Measurable fun z : E i × E i => ‖z.1‖ • (dir (e i) z.2 : E i) := fun i =>
    spin_meas.comp (measurable_fst.prodMk ((dir_meas (e i)).comp measurable_snd))
  have d := int_diff (P := fun i => (μ i).prod (stdGaussian (E i))) (X := fun i z => co (f i) (‖z.1‖ • (dir (e i) z.2 : E i)))
    (Y := fun i z => √R • co (f i) z.2) (start_small' c e hf) (fun i => (co_meas _).comp (mT i))
    (fun i => ((co_meas (f i)).comp measurable_snd).const_smul √R) hB L0 hL mφ
  have a1 : ∀ i, ∫ z, φ (co (f i) (‖z.1‖ • (dir (e i) z.2 : E i))) ∂(μ i).prod (stdGaussian (E i)) = ∫ x,
      φ (co (f i) x) ∂μ i := fun i => by
    conv_rhs => rw [← start_law (e i) (rot i)]
    exact (integral_map (f := fun x => φ (co (f i) x)) (mT i).aemeasurable (mφ.comp (co_meas _)).aestronglyMeasurable).symm
  have a2 : ∀ i, ∫ z, φ (√R • co (f i) z.2) ∂(μ i).prod (stdGaussian (E i)) =
      ∫ t, φ t ∂(stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √R • t := fun i => by
    have m1 : Measurable fun t : EuclideanSpace ℝ (Fin k) => √R • t := by fun_prop
    have e1 : ((μ i).prod (stdGaussian (E i))).map (fun z => co (f i) z.2) = stdGaussian (EuclideanSpace ℝ (Fin k)) := by
      rw [← law_co (hf i)]
      conv_rhs => rw [← map_snd μ i, Measure.map_map (co_meas _) measurable_snd]
      rfl
    rw [integral_map m1.aemeasurable mφ.aestronglyMeasurable, ← e1]
    exact (integral_map (f := fun t => φ (√R • t)) ((co_meas (f i)).comp measurable_snd).aemeasurable
      (mφ.comp m1).aestronglyMeasurable).symm
  have := d.add_const (∫ t, φ t ∂(stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √R • t)
  rw [zero_add] at this
  refine this.congr fun i => ?_
  rw [a1, a2, sub_add_cancel]

/-- One trajectory: the coordinates make a step of the limit chain up to a small error. -/
theorem one_step (c : Conc μ R) (rot : ∀ i, Rot (μ i)) (h0 : 0 < h) (R0 : 0 ≤ R) (fix : FF h 0 (R, 0) = (R, 0)) (K : ℕ)
    (e : ∀ i, Dir (E i)) {f : ∀ i, Fin k → E i} (hf : ∀ i, Orthonormal ℝ (f i)) :
    Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
      co (f i) (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K z) -
        AR k (cf h (R, 0) K).1.1 (cf h (R, 0) K).1.2 (co (f i) z.1, co (f i) z.2) := by
  -- the coefficients
  have a := ((pair_small c h).cont (cf_continuousAt R0 fix K)).comp (P := fun i => (μ i).prod (stdGaussian (E i)))
    (T := fun i z => (z.1, dir (e i) z.2)) (fun i => measurable_fst.prodMk ((dir_meas (e i)).comp measurable_snd))
    (.of_forall fun i => dir_prod (e i) (μ i))
  obtain ⟨C, hC⟩ : ∃ C : ∀ i, E i × E i → (ℝ × ℝ) × (ℝ × ℝ), C = fun i z =>
      cf (hs (Module.finrank ℝ (E i)) h) (sc (Module.finrank ℝ (E i) - 1) (z.1, dir (e i) z.2)) K := ⟨_, rfl⟩
  have a' : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => C i z - cf h (R, 0) K := by rw [hC]; exact a
  have aA : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => (C i z).1.1 - (cf h (R, 0) K).1.1 :=
    a'.of_le (.of_forall fun i z => (norm_fst_le (C i z - cf h (R, 0) K).1).trans (norm_fst_le _))
  have aB : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => (C i z).1.2 - (cf h (R, 0) K).1.2 :=
    a'.of_le (.of_forall fun i z => (norm_snd_le (C i z - cf h (R, 0) K).1).trans (norm_fst_le _))
  -- the length of the refreshed direction
  have q : Tendsto (fun i => ((Module.finrank ℝ (E i) : ℝ) - 1) / Module.finrank ℝ (E i)) atTop (𝓝 1) := by
    have := (ratio_lim c.dim).inv₀ one_ne_zero
    simpa using this
  have s := scale_small (P := fun i => (μ i).prod (stdGaussian (E i))) (c := fun i _ => √((Module.finrank ℝ (E i) : ℝ) - 1))
      (a := 1)
    (fun i z => sqrt_nonneg _) ((small_det (P := fun i => (μ i).prod (stdGaussian (E i)))
      (x := fun i => ((Module.finrank ℝ (E i) : ℝ) - 1) / Module.finrank ℝ (E i) - 1) (by simpa using q.sub_const 1)).of_le
      (.of_forall fun i z => le_of_eq (by rw [sq_sqrt (by linarith [dim_pos (E i)])]))) (snd_norm c.dim)
  rw [sqrt_one] at s
  have aBs := small_mul_limits aB s
  rw [mul_one] at aBs
  have t1 : Tight atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => co (f i) z.1 :=
    Tight.comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i => (Prod.fst : E i × E i → E i))
        (state_tight c rot e hf)
      (fun i => measurable_fst) (.of_forall (map_fst μ))
  have m1 := small_norm.mp (aA.mul (Z := fun i z => ‖((C i z).1.1 - (cf h (R, 0) K).1.1) • co (f i) z.1‖) t1
    (.of_forall fun i z => by rw [norm_norm, norm_smul]))
  have m2 := small_norm.mp (aBs.mul (Z := fun i z =>
    ‖((C i z).1.2 * (√((Module.finrank ℝ (E i) : ℝ) - 1) * ‖z.2‖⁻¹) - (cf h (R, 0) K).1.2) • co (f i) z.2‖) (snd_co hf)
    (.of_forall fun i z => by rw [norm_norm, norm_smul]))
  refine small_congr (m1.add m2) ((c.dim.eventually_ge_atTop 2).mono fun i hi => ?_)
  filter_upwards [snd_ne (μ := μ) i] with z hz
  have s0 : (0 : ℝ) < Module.finrank ℝ (E i) - 1 := by linarith
  have r := ray_cf (E := E i) rfl s0 (hs_pos hi h0) (z.1, dir (e i) z.2) K
  rw [hs_mul hi h] at r
  have r' : Ch (e i) (√(Module.finrank ℝ (E i)) * h) K z =
      (C i z).1.1 • z.1 + (C i z).1.2 • √((Module.finrank ℝ (E i) : ℝ) - 1) • (dir (e i) z.2 : E i) := by rw [hC]; exact r
  rw [r', co_add, co_smul, co_smul, co_smul, dir_of _ hz, co_smul, AR]
  module

instance scaled_prob (r : ℝ) : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => r • t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- **`thm:limit-chain`(iii).** The coordinates at the ends of the trajectories converge as a process to the autoregression with
`ρ = cos Θ`, `β = √R_c sin Θ`, `Θ = 2 K gd(δ/2)`, started from its stationary law `N(0, R_c I_k)`. -/
theorem process {δ : ℝ} (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (c : Conc μ (δ / sinh δ))
    (rot : ∀ i, Rot (μ i)) {K : ℕ} (inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i))
    (e : ∀ i, Dir (E i)) {f : ∀ i, Fin k → E i} (hf : ∀ i, Orthonormal ℝ (f i)) (n : ℕ) :
    Tendsto (fun i => fdd (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) (co_meas (f i)) (stdGaussian (E i)) (μ i) n) atTop
      (𝓝 (fdd (AR_meas k (cos (K * LimitOrbit.angle δ)) (√(δ / sinh δ) * sin (K * LimitOrbit.angle δ))) measurable_id
        (stdGaussian (EuclideanSpace ℝ (Fin k))) ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √(δ / sinh δ) • t)
            n)) := by
  have R0 : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  have fix := fix_Rc h0 d0 hd
  have o := one_step c rot h0 R0.le fix K e hf
  rw [cf_fixed h0 d0 hd fix K] at o
  refine limit_start (Λ := |cos (K * LimitOrbit.angle δ)|) (fun i => Ch_meas _ _ _) (fun i => Ch_stat (e i) (inv i))
      (AR_meas _ _ _)
    (abs_nonneg _) (fun z z' t => le_of_eq ?_) (fun i => co_meas _) (fun i => co_meas (f i)) (fun i => law_co (hf i)) o
    (start_weak c rot e hf) n
  rw [AR, AR]
  simp only [add_sub_add_right_eq_sub]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]

end RTS.RadiusCoord
