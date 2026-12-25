import RTS.HighDim.MeanField.ProductStationaryLaw

/-!
# Averages over the coordinates under the stationary law (paper: `res:mean-field`)

`lln4`: for a continuous `f` of subexponential growth in the energy, the average of `f` over the coordinates converges
to its mean under `π₁ ⊗ N(0,1)` in `L⁴` of the stationary law of the ray tracer. The start is `(x_i, √D ξ_i/|ξ|)` with
independent
pairs `(x_i, ξ_i)`, and `√D/|ξ| → 1`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanLln

open Sampler PairLaw SamplerRun MartsLimit ProductStart KickStep Coarse MeanStart
open MeanFree (Po)

/-- Convergence to zero of the mean from convergence almost everywhere and bounded second moments. -/
theorem ui {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr] {q : ℕ → Ω → ℝ}
    (mq : ∀ n, AEStronglyMeasurable (q n) Pr) (q0 : ∀ n ω, 0 ≤ q n ω) (h : ∀ᵐ ω ∂Pr, Tendsto (fun n => q n ω) atTop (𝓝 0))
    {C : ℝ} (I : ∀ n, Integrable (fun ω => q n ω ^ 2) Pr) (hC : ∀ n, ∫ ω, q n ω ^ 2 ∂Pr ≤ C) :
    Tendsto (fun n => ∫ ω, q n ω ∂Pr) atTop (𝓝 0) := by
  have C0 : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg _).trans (hC 0)
  have I1 : ∀ n, Integrable (q n) Pr := fun n =>
    ((memLp_two_iff_integrable_sq (mq n)).mpr (I n)).integrable (by norm_num)
  have l : ∀ K > 0, Tendsto (fun n => ∫ ω, min (q n ω) K ∂Pr) atTop (𝓝 0) := fun K hK => by
    have := tendsto_integral_of_dominated_convergence (F := fun n ω => min (q n ω) K) (f := fun _ => (0 : ℝ)) (μ := Pr)
      (fun _ => K) (fun n => (mq n).inf aestronglyMeasurable_const) (integrable_const _) (fun n => .of_forall fun ω => by
        rw [norm_eq_abs, abs_of_nonneg (le_min (q0 n ω) hK.le)]; exact min_le_right _ _) (by
        filter_upwards [h] with ω hω
        have := hω.min (tendsto_const_nhds (x := K))
        rwa [min_eq_left hK.le] at this)
    simpa using this
  have b : ∀ K > 0, ∀ n, ∫ ω, q n ω ∂Pr ≤ ∫ ω, min (q n ω) K ∂Pr + C / K := fun K hK n => by
    have J : Integrable (fun ω => min (q n ω) K) Pr := (I1 n).inf (integrable_const _)
    have J2 : Integrable (fun ω => q n ω ^ 2 / K) Pr := (I n).div_const _
    have a := integral_mono (I1 n) (J.add J2) fun ω => by
      simp only [Pi.add_apply]
      rcases le_total (q n ω) K with h | h
      · rw [min_eq_left h]; have : 0 ≤ q n ω ^ 2 / K := by positivity
        linarith
      · have : q n ω ≤ q n ω ^ 2 / K := by rw [le_div_iff₀ hK]; nlinarith [q0 n ω]
        rw [min_eq_right h]; linarith
    have e := integral_add J J2
    simp only [Pi.add_apply] at a
    rw [e, integral_div] at a
    refine a.trans ?_
    gcongr; exact hC n
  rw [Metric.tendsto_atTop]
  intro ε hε
  have K0 : 0 < 2 * C / ε + 1 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (l _ K0)) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right, norm_eq_abs] at h1 ⊢
  rw [abs_of_nonneg (integral_nonneg (q0 n))]
  have h2 : C / (2 * C / ε + 1) ≤ ε / 2 := by
    rw [div_le_iff₀ K0]; field_simp; nlinarith
  linarith [b _ K0 n, le_abs_self (∫ ω, min (q n ω) (2 * C / ε + 1) ∂Pr)]

variable {L l l1 : ℝ → ℝ} {n : ℕ} {ε : ℝ}

/-- Averages of independent variables. -/
theorem iid_lln {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {f : A → ℝ} (hf : MemLp f 2 ν) (n : ℕ) :
    Integrable (fun X : Fin (n + 1) → A => (avg (fun i => f (X i)) - ∫ y, f y ∂ν) ^ 2) (Measure.pi fun _ => ν) ∧
    ∫ X : Fin (n + 1) → A, (avg (fun i => f (X i)) - ∫ y, f y ∂ν) ^ 2 ∂(Measure.pi fun _ => ν) ≤
    (∫ y, f y ^ 2 ∂ν) / ((n : ℝ) + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, f y ∂ν := ⟨_, rfl⟩
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have g : MemLp (fun y => f y - m) 2 ν := hf.sub (memLp_const _)
  have g0 : ∫ y, (f y - m) ∂ν = 0 := by
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _), integral_const, probReal_univ, one_smul, hm, sub_self]
  have e : ∀ X : Fin (n + 1) → A, (avg (fun i => f (X i)) - m) ^ 2 =
      (((n : ℝ) + 1) ^ 2)⁻¹ * ((∑ i, (f (X i) - m)) * ∑ i, (f (X i) - m)) := fun X => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, avg_eq]
    push_cast; field_simp
  have mG : MemLp (fun X : Fin (n + 1) → A => ∑ i, (f (X i) - m)) 2 (Measure.pi fun _ => ν) :=
    memLp_finsetSum _ fun i _ => g.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (n + 1) => ν) i)
  rw [← hm]
  simp only [e]
  refine ⟨(mG.integrable_mul mG).const_mul _, ?_⟩
  rw [integral_const_mul, orth_pi (G := fun _ y => f y - m) (F := fun _ y => f y - m) (fun _ => g) (fun _ => g) fun _ => g0,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have v : ∫ y, (f y - m) * (f y - m) ∂ν ≤ ∫ y, f y ^ 2 ∂ν := by
    have h1 := variance_le_expectation_sq (X := f) (μ := ν) hf.aestronglyMeasurable
    rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable, ← hm] at h1
    simpa only [sq, Pi.pow_apply] using h1
  push_cast
  calc _ = (∫ y, (f y - m) * (f y - m) ∂ν) / ((n : ℝ) + 1) := by field_simp
    _ ≤ _ := by gcongr

/-- The coordinates of the start, as functions of independent pairs. -/
noncomputable def zz (X : Fin (n + 1) → LeapMap.Z) (i : Fin (n + 1)) : LeapMap.Z :=
  ((X i).1, √((n : ℝ) + 1) * ‖(WithLp.toLp 2 fun i => (X i).2 : Sp n)‖⁻¹ * (X i).2)

theorem zz_meas (i : Fin (n + 1)) : Measurable fun X : Fin (n + 1) → LeapMap.Z => zz X i := by
  unfold zz; fun_prop

theorem mu_ne (P : Po L l l1) : ∀ᵐ z ∂mu L, z.2 ≠ 0 := by
  have := prob_pr P
  have h : MeasurePreserving Prod.snd (mu L) (gaussianReal 0 1) := measurePreserving_snd
  have b : ∀ᵐ v ∂gaussianReal 0 1, v ≠ 0 := by
    have := noAtoms_gaussianReal (μ := 0) one_ne_zero
    simp [ae_iff, measure_singleton]
  exact h.quasiMeasurePreserving.ae b

theorem ph_ae (P : Po L l l1) : ∀ᵐ X ∂(Measure.pi fun _ : Fin (n + 1) => mu L), ∀ i, co (ph X) i = zz X i := by
  have := prob_mu P
  have h := (measurePreserving_eval (fun _ : Fin (n + 1) => mu L) 0).quasiMeasurePreserving.ae (mu_ne P)
  filter_upwards [h] with X hX i
  have h0 : (WithLp.toLp 2 fun i => (X i).2 : Sp n) ≠ 0 := fun e => hX (congrArg (fun v : Sp n => v 0) e)
  simp only [co, ph, zz]
  rw [dir_of _ h0]; simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]

/-- The coordinates are exchangeable. -/
theorem exch (P : Po L l l1) {f : LeapMap.Z → ℝ} (cf : Continuous f) (i : Fin (n + 1)) :
    ∫ X, (f (zz X i) - f (X i)) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => mu L) =
      ∫ X, (f (zz X 0) - f (X 0)) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => mu L) := by
  have := prob_mu P
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i 0
  have T := measurePreserving_arrowCongr' (fun _ : Fin (n + 1) => mu L) (fun _ : Fin (n + 1) => mu L) σ (MeasurableEquiv.refl _)
    fun _ => MeasurePreserving.id _
  refine Eq.trans ?_ (T.integral_comp' (g := fun X : Fin (n + 1) → LeapMap.Z => (f (zz X 0) - f (X 0)) ^ 2))
  refine integral_congr_ae (.of_forall fun X => ?_)
  beta_reduce
  have e : ∀ j, (MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl LeapMap.Z)) X j = X (σ.symm j) := fun j => rfl
  have s0 : σ.symm 0 = i := by simp [σ]
  have nn : ‖(WithLp.toLp 2 fun j => (X (σ.symm j)).2 : Sp n)‖ = ‖(WithLp.toLp 2 fun j => (X j).2 : Sp n)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sum, norm_sum]
    exact Equiv.sum_comp σ.symm fun j => (X j).2 ^ 2
  simp only [zz, e, nn, s0]

theorem radius_lim (P : Po L l l1) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => mu L),
    Tendsto (fun n => zz (Fluctuation.X (fun i (ω : ℕ → LeapMap.Z) => ω i) n ω) 0) atTop (𝓝 (ω 0)) := by
  have pm := prob_mu P
  have := prob_pr P
  let Pr : Measure (ℕ → LeapMap.Z) := Measure.infinitePi fun _ => mu L
  have hY : ∀ i, MeasurePreserving (fun ω : ℕ → LeapMap.Z => ω i) Pr (mu L) := fun i => measurePreserving_eval_infinitePi _ i
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → LeapMap.Z) => (ω i).2 ^ 2) Pr :=
    iIndepFun_infinitePi (X := fun _ (y : LeapMap.Z) => y.2 ^ 2) (by fun_prop)
  have h2 : MeasurePreserving Prod.snd (mu L) (gaussianReal 0 1) := measurePreserving_snd
  have m2 : Integrable (fun v : ℝ => v ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have I0 : Integrable (fun ω : ℕ → LeapMap.Z => (ω 0).2 ^ 2) Pr := (h2.comp (hY 0)).integrable_comp_of_integrable m2
  have S := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → LeapMap.Z) => (ω i).2 ^ 2) (μ := Pr) I0
    (fun i j hij => hi.indepFun hij) fun i => by
      have h : IdentDistrib (fun ω : ℕ → LeapMap.Z => ω i) (fun ω => ω 0) Pr Pr :=
        ⟨(hY i).measurable.aemeasurable, (hY 0).measurable.aemeasurable, by rw [(hY i).map_eq, (hY 0).map_eq]⟩
      exact h.comp (u := fun y : LeapMap.Z => y.2 ^ 2) (by fun_prop)
  have m1 : ∫ ω : ℕ → LeapMap.Z, (ω 0).2 ^ 2 ∂Pr = 1 := by
    have e1 := (h2.comp (hY 0))
    have : ∫ ω : ℕ → LeapMap.Z, (ω 0).2 ^ 2 ∂Pr = ∫ v, v ^ 2 ∂gaussianReal 0 1 := by
      rw [← e1.map_eq, integral_map e1.measurable.aemeasurable (by fun_prop)]; rfl
    rw [this]; exact PairMeans.gauss_two.1
  rw [m1] at S
  filter_upwards [S] with ω hω
  have h1 := hω.comp (tendsto_add_atTop_nat 1)
  have c : Tendsto (fun n : ℕ => (√((∑ i ∈ Finset.range (n + 1), (ω i).2 ^ 2) / ((n + 1 : ℕ) : ℝ)))⁻¹) atTop (𝓝 1) := by
    have := ((Real.continuous_sqrt.tendsto 1).comp h1).inv₀ (by simp)
    simpa [Function.comp_def] using this
  have key : ∀ n : ℕ, zz (Fluctuation.X (fun i (ω : ℕ → LeapMap.Z) => ω i) n ω) 0 =
      ((ω 0).1, (√((∑ i ∈ Finset.range (n + 1), (ω i).2 ^ 2) / ((n + 1 : ℕ) : ℝ)))⁻¹ * (ω 0).2) := fun n => by
    have e1 : ‖(WithLp.toLp 2 fun i => (Fluctuation.X (fun i (ω : ℕ → LeapMap.Z) => ω i) n ω i).2 : Sp n)‖ =
        √(∑ i ∈ Finset.range (n + 1), (ω i).2 ^ 2) := by
      rw [← sqrt_sq (norm_nonneg _), norm_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun i => (ω i).2 ^ 2) (n + 1)
    unfold zz
    rw [e1, sqrt_div (Finset.sum_nonneg fun i _ => sq_nonneg _), inv_div]
    push_cast
    rw [div_eq_mul_inv]; rfl
  simp only [key]
  have := (tendsto_const_nhds (x := (ω 0).1)).prodMk_nhds (c.mul_const (ω 0).2)
  rwa [one_mul] at this

theorem one_le (P : Po L l l1) (h0 : 0 < ε) : ∃ c, 0 ≤ c ∧ ∀ z, 1 ≤ c * exp (ε * En L z) := by
  obtain ⟨b, hb⟩ := P.low
  refine ⟨exp (-(ε * b)), (exp_pos _).le, fun z => ?_⟩
  rw [← exp_add]
  refine one_le_exp ?_
  have := hb z.1
  rw [En]; nlinarith [sq_nonneg z.2, mul_nonneg h0.le (sub_nonneg.mpr this), mul_nonneg h0.le (sq_nonneg z.2)]

/-- Lower powers under the weight of a higher one. -/
theorem low_pow (P : Po L l l1) (h0 : 0 < ε) : ∃ c, 0 ≤ c ∧ ∀ (f : LeapMap.Z → ℝ) (C : ℝ),
    (∀ z, f z ^ (2 * 3) ≤ C * exp (ε * En L z)) →
    (∀ z, f z ^ (2 * 1) ≤ (C + c) * exp (ε * En L z)) ∧ ∀ z, f z ^ (2 * 2) ≤ (C + c) * exp (ε * En L z) := by
  obtain ⟨c, c0, hc⟩ := one_le P h0
  refine ⟨c, c0, fun f C h => ⟨fun z => ?_, fun z => ?_⟩⟩
  · have a := h z
    have b := hc z
    have : f z ^ (2 * 1) ≤ f z ^ (2 * 3) + 1 := by
      rw [pow_mul, pow_mul]
      have t0 := sq_nonneg (f z)
      generalize f z ^ 2 = t at t0 ⊢
      nlinarith [sq_nonneg (t - 1), mul_nonneg t0 (sq_nonneg (t - 1)), sq_nonneg t]
    linarith
  · have a := h z
    have b := hc z
    have : f z ^ (2 * 2) ≤ f z ^ (2 * 3) + 1 := by
      rw [pow_mul, pow_mul]
      have t0 := sq_nonneg (f z)
      generalize f z ^ 2 = t at t0 ⊢
      nlinarith [sq_nonneg (t - 1), mul_nonneg t0 (sq_nonneg (t - 1)), sq_nonneg t]
    linarith

theorem mp_law (P : Po L l l1) (n : ℕ) : HasLaw (fun ω => Fluctuation.X (fun i (ω : ℕ → LeapMap.Z) => ω i) n ω)
    (Measure.pi fun _ : Fin (n + 1) => mu L) (Measure.infinitePi fun _ : ℕ => mu L) := by
  have := prob_mu P
  refine X_law (fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩) ?_ n
  exact iIndepFun_infinitePi (X := fun _ (y : LeapMap.Z) => y) (by fun_prop)

/-- Integrals under the stationary law in independent pairs. -/
theorem int_zz (P : Po L l l1) {F : Phase (Sp n) → ℝ} (mF : Measurable F) {G : (Fin (n + 1) → LeapMap.Z) → ℝ}
    (h : ∀ z X, (∀ i, co z i = zz X i) → F z = G X) :
    (Integrable F (rh L n) ↔ Integrable G (Measure.pi fun _ : Fin (n + 1) => mu L)) ∧
      ∫ z, F z ∂rh L n = ∫ X, G X ∂(Measure.pi fun _ : Fin (n + 1) => mu L) := by
  have e : (fun X => F (ph X)) =ᵐ[Measure.pi fun _ : Fin (n + 1) => mu L] G := by
    filter_upwards [ph_ae P] with X hX
    exact h _ _ hX
  rw [← start_law P]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure mF.aestronglyMeasurable ph_meas.aemeasurable]
    exact integrable_congr e
  · rw [integral_map ph_meas.aemeasurable mF.aestronglyMeasurable]
    exact integral_congr_ae e

/-- The effect of the normalization of the velocity on one coordinate tends to zero. -/
theorem diff_lim (P : Po L l l1) (H : Ex L ε) {f : LeapMap.Z → ℝ} (cf : Continuous f) {C : ℝ}
    (hf : ∀ z, f z ^ (2 * 2) ≤ C * exp (ε * En L z)) :
    Tendsto (fun n => ∫ X, (f (zz X 0) - f (X 0)) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => mu L)) atTop (𝓝 0) := by
  have pm := prob_mu P
  let R : (n : ℕ) → (ℕ → LeapMap.Z) → (Fin (n + 1) → LeapMap.Z) :=
    fun n ω => Fluctuation.X (fun i (ω : ℕ → LeapMap.Z) => ω i) n ω
  have hR := fun n => mp_law P n
  have mq : ∀ n, Measurable fun X : Fin (n + 1) → LeapMap.Z => (f (zz X 0) - f (X 0)) ^ 2 := fun n =>
    ((cf.measurable.comp (zz_meas 0)).sub (cf.measurable.comp (measurable_pi_apply 0))).pow_const 2
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((by rw [pow_mul]; positivity : (0 : ℝ) ≤ f 0 ^ (2 * 2)).trans (hf 0)) (exp_pos _)
  -- fourth moments
  have b1 : ∀ n, Integrable (fun X : Fin (n + 1) → LeapMap.Z => f (zz X 0) ^ (2 * 2)) (Measure.pi fun _ : Fin (n + 1) => mu L) ∧
      ∫ X, f (zz X 0) ^ (2 * 2) ∂(Measure.pi fun _ : Fin (n + 1) => mu L) ≤ C * mo L ε := fun n => by
    obtain ⟨a, b⟩ := int_zz P (n := n) (F := fun z => f (co z 0) ^ (2 * 2)) (G := fun X => f (zz X 0) ^ (2 * 2))
      (((cf.comp (co_cont 0)).pow _).measurable) fun z X h => by rw [h 0]
    obtain ⟨c, d⟩ := coord_exp P H.pos H.lt H.i1 (0 : Fin (n + 1))
    have I : Integrable (fun z => f (co z 0) ^ (2 * 2)) (rh L n) :=
      (c.const_mul C).mono' ((cf.comp (co_cont 0)).pow _).aestronglyMeasurable (.of_forall fun z => by
        rw [norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]; exact hf _)
    refine ⟨a.mp I, ?_⟩
    rw [← b]
    refine (integral_mono I (c.const_mul C) fun z => hf _).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left d C0
  have b2 : ∀ n, Integrable (fun X : Fin (n + 1) → LeapMap.Z => f (X 0) ^ (2 * 2)) (Measure.pi fun _ : Fin (n + 1) => mu L) ∧
      ∫ X, f (X 0) ^ (2 * 2) ∂(Measure.pi fun _ : Fin (n + 1) => mu L) ≤ C * mo L ε := fun n => by
    have I : Integrable (fun z => f z ^ (2 * 2)) (mu L) :=
      (H.i2.const_mul C).mono' (cf.pow _).aestronglyMeasurable (.of_forall fun z => by
        rw [norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]; exact hf _)
    refine ⟨integrable_comp_eval (μ := fun _ : Fin (n + 1) => mu L) (i := 0) (f := fun z => f z ^ (2 * 2)) I, ?_⟩
    rw [integral_comp_eval (μ := fun _ : Fin (n + 1) => mu L) (i := 0) (f := fun z => f z ^ (2 * 2))
      (cf.pow _).aestronglyMeasurable]
    refine (integral_mono I (H.i2.const_mul C) fun z => hf _).trans ?_
    rw [integral_const_mul]; rfl
  have b3 : ∀ n (X : Fin (n + 1) → LeapMap.Z), ((f (zz X 0) - f (X 0)) ^ 2) ^ 2 ≤
      8 * (f (zz X 0) ^ (2 * 2) + f (X 0) ^ (2 * 2)) := fun n X => by
    generalize f (zz X 0) = a
    generalize f (X 0) = b
    have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    rw [show (2 * 2 : ℕ) = 4 from rfl]
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have b4 : ∀ n, Integrable (fun X : Fin (n + 1) → LeapMap.Z => ((f (zz X 0) - f (X 0)) ^ 2) ^ 2)
    (Measure.pi fun _ : Fin (n + 1) => mu L) ∧
      ∫ X, ((f (zz X 0) - f (X 0)) ^ 2) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => mu L) ≤ 8 * (C * mo L ε + C * mo L ε) :=
      fun n => by
    have J := ((b1 n).1.add (b2 n).1).const_mul 8
    have I := J.mono' ((mq n).pow_const 2).aestronglyMeasurable (.of_forall fun X => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact b3 n X)
    refine ⟨I, (integral_mono I J (b3 n)).trans ?_⟩
    have := integral_add (b1 n).1 (b2 n).1
    simp only [Pi.add_apply]
    rw [integral_const_mul, this]
    linarith [(b1 n).2, (b2 n).2]
  have key := ui (Pr := Measure.infinitePi fun _ : ℕ => mu L) (q := fun n ω => (f (zz (R n ω) 0) - f (R n ω 0)) ^ 2)
    (C := 8 * (C * mo L ε + C * mo L ε)) (fun n => ((mq n).comp_aemeasurable (hR n).aemeasurable).aestronglyMeasurable)
    (fun n ω => sq_nonneg _) (by
      filter_upwards [radius_lim P] with ω hω
      have := (((cf.tendsto _).comp hω).sub_const (f (ω 0))).pow 2
      rw [sub_self, zero_pow two_ne_zero] at this
      exact this) (fun n => by
      have := (b4 n).1
      rw [← (hR n).map_eq] at this
      exact this.comp_aemeasurable (hR n).aemeasurable) (fun n => by
      have := (hR n).integral_comp (f := fun X => ((f (zz X 0) - f (X 0)) ^ 2) ^ 2) ((mq n).pow_const 2).aestronglyMeasurable
      exact (le_of_eq this).trans (b4 n).2)
  refine key.congr fun n => ?_
  exact (hR n).integral_comp (f := fun X => (f (zz X 0) - f (X 0)) ^ 2) (mq n).aestronglyMeasurable

/-- **Averages under the stationary law**, in mean square. -/
theorem lln2 (P : Po L l l1) (H : Ex L ε) {f : LeapMap.Z → ℝ} (cf : Continuous f) {C : ℝ}
    (hf : ∀ z, f z ^ (2 * 3) ≤ C * exp (ε * En L z)) :
    Tendsto (fun n => ∫ z, (Av f z - ∫ y, f y ∂mu L) ^ 2 ∂rh L n) atTop (𝓝 0) := by
  have pm := prob_mu P
  obtain ⟨c, c0, hc⟩ := low_pow P H.pos
  obtain ⟨h2, h4⟩ := hc f C hf
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, f y ∂mu L := ⟨_, rfl⟩
  have F2 : MemLp f 2 (mu L) := by
    rw [memLp_two_iff_integrable_sq cf.aestronglyMeasurable]
    refine (H.i2.const_mul (C + c)).mono' (cf.pow _).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h2 z
  have b : ∀ n : ℕ, ∫ z, (Av f z - m) ^ 2 ∂rh L n ≤
      2 * ∫ X, (f (zz X 0) - f (X 0)) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => mu L) +
      2 * ((∫ y, f y ^ 2 ∂mu L) / ((n : ℝ) + 1)) := fun n => by
    have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨Ia, Ib⟩ := iid_lln F2 n
    rw [← hm] at Ia Ib
    have d1 : ∀ i, Integrable (fun X : Fin (n + 1) → LeapMap.Z => (f (zz X i) - f (X i)) ^ 2) (Measure.pi fun _ : Fin (n + 1) =>
      mu L) := fun i => by
      have e1 : Integrable (fun X : Fin (n + 1) → LeapMap.Z => f (zz X i) ^ 2) (Measure.pi fun _ : Fin (n + 1) => mu L) := by
        refine (int_zz P (n := n) (F := fun z => f (co z i) ^ 2) (((cf.comp (co_cont i)).pow _).measurable) fun z X h => by
          rw [h i]).1.mp ?_
        refine ((coord_exp P H.pos H.lt H.i1 i).1.const_mul (C + c)).mono' ((cf.comp (co_cont i)).pow _).aestronglyMeasurable
          (.of_forall fun z => ?_)
        rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h2 _
      have e2 : Integrable (fun X : Fin (n + 1) → LeapMap.Z => f (X i) ^ 2) (Measure.pi fun _ : Fin (n + 1) => mu L) :=
        integrable_comp_eval (μ := fun _ : Fin (n + 1) => mu L) (i := i) (f := fun z => f z ^ 2) F2.integrable_sq
      refine ((e1.add e2).const_mul 2).mono' (((cf.measurable.comp (zz_meas i)).sub (cf.measurable.comp
        (measurable_pi_apply i))).pow_const 2).aestronglyMeasurable (.of_forall fun X => ?_)
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (f (zz X i) + f (X i))]
    have J1 : Integrable (fun X : Fin (n + 1) → LeapMap.Z => avg fun i => (f (zz X i) - f (X i)) ^ 2)
      (Measure.pi fun _ : Fin (n + 1) => mu L) :=
      (integrable_finsetSum _ fun i _ => d1 i).div_const _
    obtain ⟨-, e⟩ := int_zz P (n := n) (F := fun z => (Av f z - m) ^ 2) (G := fun X => (avg (fun i => f (zz X i)) - m) ^ 2)
      ((((Av_cont cf).sub continuous_const).pow 2).measurable) fun z X h => by simp only [Av, h]
    rw [e]
    have pt : ∀ X : Fin (n + 1) → LeapMap.Z, (avg (fun i => f (zz X i)) - m) ^ 2 ≤
        2 * (avg fun i => (f (zz X i) - f (X i)) ^ 2) + 2 * (avg (fun i => f (X i)) - m) ^ 2 := fun X => by
      have a := avg_pow 1 fun i => f (zz X i) - f (X i)
      rw [avg_sub, mul_one] at a
      nlinarith [sq_nonneg (avg (fun i => f (zz X i)) - avg (fun i => f (X i)) - (avg (fun i => f (X i)) - m))]
    have J := (J1.const_mul 2).add (Ia.const_mul 2)
    refine (integral_mono_of_nonneg (.of_forall fun X => sq_nonneg _) J (.of_forall pt)).trans ?_
    have a := integral_add (J1.const_mul 2) (Ia.const_mul 2)
    simp only [Pi.add_apply] at a ⊢
    rw [a, integral_const_mul, integral_const_mul]
    have q : ∫ X : Fin (n + 1) → LeapMap.Z, (avg fun i => (f (zz X i) - f (X i)) ^ 2) ∂(Measure.pi fun _ : Fin (n + 1) => mu L) =
        ∫ X, (f (zz X 0) - f (X 0)) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => mu L) := by
      unfold avg
      rw [integral_div, integral_finsetSum _ fun i _ => d1 i, Finset.sum_congr rfl fun i _ => exch P cf i, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_div_assoc, mul_div_cancel₀]
      simp; positivity
    rw [q]
    gcongr
  rw [← hm]
  have l1 := (diff_lim P H cf h4).const_mul 2
  have l2 : Tendsto (fun n : ℕ => 2 * ((∫ y, f y ^ 2 ∂mu L) / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) := by
    refine Tendsto.const_mul 2 ?_
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have := l1.add l2
  simp only [mul_zero, add_zero] at this
  exact squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _) b this

/-- **Averages under the stationary law**, in `L⁴`, with a uniform bound. -/
theorem lln4 (P : Po L l l1) (H : Ex L ε) {f : LeapMap.Z → ℝ} (cf : Continuous f) {C : ℝ}
    (hf : ∀ z, f z ^ (2 * 3) ≤ C * exp (ε * En L z)) :
    Tendsto (fun n => ∫ z, (Av f z - ∫ y, f y ∂mu L) ^ 4 ∂rh L n) atTop (𝓝 0) := by
  have pr := fun n => prob_rh P (n := n)
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, f y ∂mu L := ⟨_, rfl⟩
  have h2 := lln2 P H cf hf
  rw [← hm] at h2 ⊢
  obtain ⟨c, c0, hc⟩ := low_pow P H.pos
  obtain ⟨g2, -⟩ := hc f C hf
  have M6 := fun n => av_moment P H (n := n) (k := 3) cf hf
  have M2 := fun n => av_moment P H (n := n) (k := 1) cf g2
  obtain ⟨B, hB⟩ : ∃ B, B = 32 * (C * mo L ε + m ^ 6) := ⟨_, rfl⟩
  have I2 : ∀ n, Integrable (fun z => (Av f z - m) ^ 2) (rh L n) := fun n => by
    have a : MemLp (Av f) 2 (rh L n) := (memLp_two_iff_integrable_sq (Av_cont cf).aestronglyMeasurable).mpr (M2 n).1
    exact (a.sub (memLp_const m)).integrable_sq
  have p6 : ∀ a : ℝ, (a - m) ^ 6 ≤ 32 * (a ^ (2 * 3) + m ^ 6) := fun a => by
    have := Even.add_pow_le (n := 6) (a := a) (b := -m) (by decide)
    rw [Even.neg_pow (by decide), ← sub_eq_add_neg] at this
    exact this.trans (le_of_eq (by norm_num))
  have I6 : ∀ n, Integrable (fun z => (Av f z - m) ^ 6) (rh L n) ∧ ∫ z, (Av f z - m) ^ 6 ∂rh L n ≤ B := fun n => by
    have J := ((M6 n).1.add (integrable_const (m ^ 6))).const_mul 32
    have I : Integrable (fun z => (Av f z - m) ^ 6) (rh L n) :=
      J.mono' (((Av_cont cf).sub continuous_const).pow 6).aestronglyMeasurable
      (.of_forall fun z => by rw [norm_eq_abs, abs_of_nonneg (by positivity)]; exact p6 _)
    refine ⟨I, (integral_mono I J fun z => p6 _).trans ?_⟩
    have := integral_add (M6 n).1 (integrable_const (m ^ 6))
    simp only [Pi.add_apply]
    rw [integral_const_mul, this, integral_const, probReal_univ, one_smul, hB]
    linarith [(M6 n).2]
  have B0 : 0 ≤ B := (integral_nonneg fun z => by positivity).trans (I6 0).2
  have key : ∀ κ > 0, ∀ n, ∫ z, (Av f z - m) ^ 4 ∂rh L n ≤ κ⁻¹ * ∫ z, (Av f z - m) ^ 2 ∂rh L n + κ * B := fun κ hκ n => by
    have J := ((I2 n).const_mul κ⁻¹).add ((I6 n).1.const_mul κ)
    have a : ∀ z : Phase (Sp n), (Av f z - m) ^ 4 ≤ κ⁻¹ * (Av f z - m) ^ 2 + κ * (Av f z - m) ^ 6 := fun z => by
      generalize Av f z - m = y
      have : κ⁻¹ * y ^ 2 + κ * y ^ 6 - 2 * y ^ 4 = κ⁻¹ * (y - κ * y ^ 3) ^ 2 := by field_simp; ring
      have p : 0 ≤ κ⁻¹ * (y - κ * y ^ 3) ^ 2 := by positivity
      nlinarith [sq_nonneg (y ^ 2)]
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity) J (.of_forall a)).trans ?_
    have b := integral_add ((I2 n).const_mul κ⁻¹) ((I6 n).1.const_mul κ)
    simp only [Pi.add_apply] at b ⊢
    rw [b, integral_const_mul, integral_const_mul]
    gcongr; exact (I6 n).2
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have κ0 : 0 < δ / (2 * (B + 1)) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h2.const_mul (δ / (2 * (B + 1)))⁻¹)) (δ / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [mul_zero, dist_zero_right, norm_eq_abs] at h1
  rw [dist_zero_right, norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => by positivity)]
  have h3 : δ / (2 * (B + 1)) * B < δ / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith [key _ κ0 n, le_abs_self ((δ / (2 * (B + 1)))⁻¹ * ∫ z, (Av f z - m) ^ 2 ∂rh L n)]

end RTS.MeanLln
