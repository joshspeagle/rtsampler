import RTS.Bias.NoisySchemes.RecordsInsideTrajectory

/-!
# The noise shift of the records (paper: `prop:noisy-scheme`(iv))

`noise_dens`: the noise changes the mean weight of `k` steps by `h² κ̄ (c σ²/12) (L(x) - L(x_T))`, uniformly in `k` and in
the scheme of the first step. `noise_grow`: this change has the order `h²` with at most exponential growth in the start.
`NmixScheme.record_shift` uses both for the records.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixShift

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord BiasPot BiasErgodic
open BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixGrow NmixMerge NmixLocal NmixNear NmixSum NmixChain NmixMinor NmixLimit NmixMain NmixRecord
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one nsrc along_one pw along int_cont gr_dir)
open BiasNoise (Pot covL covL_eq pot_L L_growth L0_growth gr_fst pos_int)
open GapWord (sg)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ} {α : J → ℝ} {T : J → List Sub} (P : Measure J) [IsProbabilityMeasure P]

/-- The mean over the choices with a given first member. -/
noncomputable def Eo (L : E → ℝ) (α : J → ℝ) (T : J → List Sub) (P : Measure J) [IsProbabilityMeasure P] (σ t : ℝ) (k : ℕ)
    (o : Option J)
    (f : Phase E → ℝ) (z : Phase E) : ℝ := ∫ c, Ew L σ (xn α T t k (ex o c)) f z ∂seqL P

theorem Eo_bd (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) {S Sg B : ℝ} (S0 : 0 ≤ S) (B0 : 0 ≤ B) :
    ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧ ∀ σ, |σ| ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ k : ℕ,
        k * t ≤ S → ∀ (o : Option J) (f : Phase E → ℝ), Measurable f →
      ∀ A, (∀ z, |f z| ≤ A * exp (B * ‖z.1‖)) → ∀ z : Phase E,
        (∀ c, |Ew L σ (xn α T t k (ex o c)) f z| ≤ A * (A' * exp (B' * ‖z.1‖))) ∧
            |Eo L α T P σ t k o f z| ≤ A * (A' * exp (B' * ‖z.1‖)) := by
  obtain ⟨A', B', A0, B0', H⟩ := Ec_bd P (α := α) (T := T) h hT (Sg := Sg) S0 B0
  refine ⟨A', B', A0, B0', fun σ hσ t t0 t1 k kt o f mf A hf z => ?_⟩
  have h1 := fun c => (H σ hσ t t0 t1 k kt f mf A hf z).1 (ex o c)
  refine ⟨h1, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := seqL P) (f := fun c => Ew L σ (xn α T t k (ex o c)) f z) (.of_forall h1)
  rwa [probReal_univ, mul_one] at this

theorem Eo_int (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {S t : ℝ} (S0 : 0 ≤ S) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {k : ℕ}
    (kt : k * t ≤ S) {f : Phase E → ℝ} (gf : Gr f) (o : Option J) (z : Phase E) :
    Integrable (fun c => Ew L σ (xn α T t k (ex o c)) f z) (seqL P) := by
  obtain ⟨mf, A, B, A0, B0, hf⟩ := id gf
  obtain ⟨A', B', -, -, H⟩ := Eo_bd P (α := α) (T := T) h hT (Sg := |σ|) S0 B0
  have m0 := Ew_meas (L := L) h hT σ t0 t1 kt gf
  have m1 := (m0.comp (measurable_prodMk_right (y := z))).comp (meas_ex o)
  exact Integrable.of_bound m1.aestronglyMeasurable _ (.of_forall (H σ le_rfl t t0 t1 k kt o f mf A hf z).1)

theorem Eo_gr (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {S t : ℝ} (S0 : 0 ≤ S) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {k : ℕ}
    (kt : k * t ≤ S) {f : Phase E → ℝ} (gf : Gr f) (o : Option J) : Gr (Eo L α T P σ t k o f) := by
  obtain ⟨mf, A, B, A0, B0, hf⟩ := id gf
  obtain ⟨A', B', A0', B0', H⟩ := Eo_bd P (α := α) (T := T) h hT (Sg := |σ|) S0 B0
  refine ⟨?_, A * A', B', by positivity, B0', fun z => by rw [mul_assoc]; exact (H σ le_rfl t t0 t1 k kt o f mf A hf z).2⟩
  have m0 := Ew_meas (L := L) h hT σ t0 t1 kt gf
  have m1 := m0.comp (((meas_ex o).comp measurable_snd).prodMk measurable_fst : Measurable fun p :
      Phase E × (ℕ → J) => (ex o p.2, p.1))
  have m2 := (m1.stronglyMeasurable.integral_prod_right' (ν := seqL P)).measurable
  exact m2

omit [Nontrivial E] in
theorem Ew_lin (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {l : List Sub} (hl : Ad S l) {f g : Phase E → ℝ} (gf : Gr f) (gg : Gr g)
    (x : ℝ)
    (z : Phase E) : Ew L σ l (fun y => f y + x * g y) z = Ew L σ l f z + x * Ew L σ l g z := by
  have i1 := Ew_int h σ hl gf z
  have i2 := Ew_int h σ hl gg z
  rw [Ew, Ew, Ew, ← integral_const_mul, ← integral_add i1 (i2.const_mul x)]
  exact integral_congr_ae (.of_forall fun ω => by simp only []; ring)

theorem Eo_lin (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {S t : ℝ} (S0 : 0 ≤ S) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {k : ℕ}
    (kt : k * t ≤ S) {f g : Phase E → ℝ} (gf : Gr f) (gg : Gr g) (o : Option J) (x : ℝ) (z : Phase E) :
    Eo L α T P σ t k o (fun y => f y + x * g y) z = Eo L α T P σ t k o f z + x * Eo L α T P σ t k o g z := by
  have i1 := Eo_int P h hT σ S0 t0 t1 kt gf o z
  have i2 := Eo_int P h hT σ S0 t0 t1 kt gg o z
  rw [Eo, Eo, Eo, ← integral_const_mul, ← integral_add i1 (i2.const_mul x)]
  exact integral_congr_ae (.of_forall fun c => Ew_lin h σ (xn_ad hT t0 t1 kt _) gf gg x z)

/-- The means of a continuous function converge to its values along the flow. -/
theorem Eo_avg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S R Sg : ℝ} (S0 : 0 < S)
    (R0 : 0 ≤ R) (Sg0 : 0 ≤ Sg) {f : Phase E → ℝ} (cf : Continuous f) (gf : Gr f) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ o : Option J, ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Eo L α T P σ (S / K) k o f z - f (fl L (k * (S / K)) z)| ≤ ε := by
  filter_upwards
      [(tend_step S0).eventually ev_unit, (tend_step S0).eventually (avg_traj (α := α) (T := T) h hD hT S0.le R0 Sg0 cf gf ε0),
    eventually_gt_atTop 0] with K ht H K0 σ σ0 σ1 o k hk z hz
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have kt : (k : ℝ) * (S / K) ≤ S := by
    have h1 : (k : ℝ) ≤ K := by exact_mod_cast hk
    calc (k : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right h1 ht.1.le
      _ = S := by field_simp
  have i := Eo_int P h hT σ S0.le ht.1.le ht.2 kt gf o z
  have e : Eo L α T P σ (S / K) k o f z - f (fl L (k * (S / K)) z) =
      ∫ c, (Ew L σ (xn α T (S / K) k (ex o c)) f z - f (fl L (k * (S / K)) z)) ∂seqL P := by
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := seqL P) (C := ε)
    (f := fun c => Ew L σ (xn α T (S / K) k (ex o c)) f z - f (fl L (k * (S / K)) z))
        (.of_forall fun c => (H σ σ0 σ1 k (ex o c) kt z hz).1)
  rwa [probReal_univ, mul_one] at this

omit [Fintype J] in
theorem lam_meas [Finite J] (i : ℕ) : Measurable fun c : ℕ → J => lam α T (pe none (ch i c)) (c i) := by
  haveI := Fintype.ofFinite J
  cases i with
  | zero => exact (measurable_of_finite fun j => lam α T none j).comp (measurable_pi_apply 0)
  | succ i => simp only [ch_pe]; exact meas_two (fun j k => lam α T (some j) k) i (i + 1)

/-- After the first two steps the mean of the noise constant is `κ̄`. -/
theorem lam_two (o : Option J) (i : ℕ) : ∫ c, lam α T (pe none (ch (i + 2) (ex o c))) (ex o c (i + 2)) ∂seqL P = kb α T P := by
  simp only [ch_pe]
  rw [← lam_mean]
  cases o with
  | none => exact mean_two P (fun j k => lam α T (some j) k) (i + 1)
  | some j => exact mean_two P (fun j k => lam α T (some j) k) i

theorem two_terms {q : ℝ} (q0 : 0 ≤ q) (k : ℕ) : ∑ i ∈ Finset.range k, (if i < 2 then q else 0) ≤ 2 * q := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : ((Finset.range k).filter fun i => i < 2).card ≤ 2 :=
    (Finset.card_le_card (t := Finset.range 2) fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2).trans
        (Finset.card_range 2).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) q0

/-- A bound of the noise constants of the steps. -/
theorem lam_bd : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (o : Option J) (j : J), |lam α T o j| ≤ Λ := by
  obtain ⟨f, hf⟩ : ∃ f : Option J × J → ℝ, f = fun p => |lam α T p.1 p.2| := ⟨_, rfl⟩
  have f0 : ∀ p, 0 ≤ f p := fun p => by rw [hf]; exact abs_nonneg _
  refine ⟨∑ p, f p, Finset.sum_nonneg fun p _ => f0 p, fun o j => ?_⟩
  have := Finset.single_le_sum (s := Finset.univ) (f := f) (fun p _ => f0 p) (Finset.mem_univ (o, j))
  rw [hf] at this ⊢
  exact this

/-- The mean over the choices of a sum with the noise constants of the steps. Only the first two steps differ from `κ̄`. -/
theorem lam_sum (o : Option J) (k : ℕ) (s : ℕ → ℝ) {X' Λ : ℝ} (X0' : 0 ≤ X') (sX : ∀ i ∈ Finset.range k, |s i| ≤ X')
    (Λ0 : 0 ≤ Λ)
    (lΛ : ∀ (o : Option J) (j : J), |lam α T o j| ≤ Λ) :
    Integrable (fun c => ∑ i ∈ Finset.range k, lam α T (pe none (ch i (ex o c))) (ex o c i) * s i) (seqL P) ∧
      |∫ c, ∑ i ∈ Finset.range k, lam α T (pe none (ch i (ex o c))) (ex o c i) * s i ∂seqL P - kb α T P * ∑ i ∈ Finset.range k,
          s i| ≤
        2 * ((Λ + |kb α T P|) * X') := by
  have iT : ∀ i, Integrable (fun c => lam α T (pe none (ch i (ex o c))) (ex o c i)) (seqL P) := fun i =>
    Integrable.of_bound ((lam_meas i).comp (meas_ex o)).aestronglyMeasurable Λ (.of_forall fun c => lΛ _ _)
  refine ⟨integrable_finsetSum _ fun i _ => (iT i).mul_const _, ?_⟩
  have e : ∫ c, ∑ i ∈ Finset.range k, lam α T (pe none (ch i (ex o c))) (ex o c i) * s i ∂seqL P - kb α T P * ∑ i ∈
      Finset.range k, s i =
      ∑ i ∈ Finset.range k, (∫ c, lam α T (pe none (ch i (ex o c))) (ex o c i) ∂seqL P - kb α T P) * s i := by
    rw [integral_finsetSum _ fun i _ => (iT i).mul_const _, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans (two_terms (by positivity) k))
  split_ifs with h2'
  · rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (sX i hi) (abs_nonneg _) (by positivity)
    have := norm_integral_le_of_norm_le_const (μ := seqL P) (C := Λ)
        (f := fun c => lam α T (pe none (ch i (ex o c))) (ex o c i))
      (.of_forall fun c => lΛ _ _)
    rwa [probReal_univ, mul_one] at this
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    rw [lam_two, sub_self, zero_mul, abs_zero]

/-- **The noise share of the mean weight**, uniformly in the number of steps and in the scheme of the first step. -/
theorem noise_dens (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg R : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ o : Option J, ∀ k ≤ K,
        ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Eo L α T P σ (S / K) k o (fun _ => 1) z - Eo L α T P 0 (S / K) k o (fun _ => 1) z -
        (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * kb α T P * (L z.1 - L (fl L (k * (S / K)) z).1))| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨X', X0', hX'⟩ := BiasOne.phase_bdd (sg_cont h) (R + S)
  obtain ⟨Λ, Λ0, lΛ⟩ := lam_bd (α := α) (T := T)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = nn⁻¹ * Sg ^ 2 / 12 := ⟨_, rfl⟩
  have Θ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kb α T P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Λ + |κ|) * X' := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨K₀, k0, HR⟩ := BiasExp.riemann h S0 R (sg_cont h) (ε := ε / (4 * (Θ * |κ| + 1))) (by positivity)
  filter_upwards
      [(tend_step S0).eventually ev_unit, (tend_step S0).eventually
          (step_sum (α := α) (T := T) h hD hT S0.le R0 Sg0 (ε := ε / 4) (by positivity)),
    (tend_step S0).eventually (ev_mul (Θ * (2 * Q)) (ε := ε / 4) (by positivity)), eventually_ge_atTop K₀] with K ht h1 h3 hK σ
        σ0 σ1 o k hk z hz
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h2 := HR K hK k hk z hz
  obtain ⟨t, htt⟩ : ∃ t, t = S / (K : ℝ) := ⟨_, rfl⟩
  have Kt : (K : ℝ) * t = S := by rw [htt]; field_simp
  rw [← htt] at ht h1 h2 h3 ⊢
  rw [← hκ]
  obtain ⟨t0, t1⟩ := ht
  have kt : (k : ℝ) * t ≤ S := by rw [← Kt]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) t0.le
  have e1 : ∫ r in (0 : ℝ)..(k * t), sg L (fl L r z) = L z.1 - L (fl L (k * t) z).1 := by
    rw [← along_one h (k * t) z, along]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp [pw, sg]
  rw [e1] at h2
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = nn⁻¹ * σ ^ 2 / 12 := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θ1 : θ ≤ Θ := by
    rw [hθ, hΘ]
    have : σ ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ σ0 σ1 2
    gcongr
  rw [← hθ]
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun i : ℕ => sg L (fl L (i * t) z) := ⟨_, rfl⟩
  have sX : ∀ i ∈ Finset.range k, |s i| ≤ X' := fun i hi => by
    rw [hs]
    refine hX' _ ((fl_norm h (by positivity) z).trans (add_le_add hz ?_))
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) t0.le).trans kt
  -- the noise terms for given choices
  obtain ⟨U, hU⟩ : ∃ U : (ℕ → J) → ℝ, U = fun c => ∑ i ∈ Finset.range k, lam α T (pe none (ch i (ex o c))) (ex o c i) * s i :=
      ⟨_, rfl⟩
  have b : ∀ c : ℕ → J, |Ew L σ (xn α T t k (ex o c)) (fun _ => 1) z - Ew L 0 (xn α T t k (ex o c)) (fun _ => 1) z - t ^
      3 * (θ * U c)| ≤
      ε / 2 * t ^ 2 := fun c => by
    have a1 := h1 σ σ0 σ1 k (ex o c) kt z hz
    have a2 := h1 0 le_rfl Sg0 k (ex o c) kt z hz
    have e : t ^ 3 * (θ * U c) = t ^ 3 * ∑ i ∈ Finset.range k,
        Gl α T L σ (pe none (ch i (ex o c))) (ex o c i) (fl L (i * t) z) -
        t ^ 3 * ∑ i ∈ Finset.range k, Gl α T L 0 (pe none (ch i (ex o c))) (ex o c i) (fl L (i * t) z) := by
      rw [hU, hs, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Gl_eq]; rw [hθ]; ring
    have e2 : ∀ A B C D : ℝ, A - B - (C - D) = (A - 1 - C) - (B - 1 - D) := fun A B C D => by ring
    rw [e, e2]
    exact (abs_sub _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))
  -- the means of the noise constants
  obtain ⟨iU, mU⟩ := lam_sum P o k s X0' sX Λ0 lΛ (α := α) (T := T)
  rw [← hκ, ← hQ] at mU
  rw [← hU] at iU
  have mU : |∫ c, U c ∂seqL P - κ * ∑ i ∈ Finset.range k, s i| ≤ 2 * Q := by rw [hU]; exact mU
  -- the mean over the choices
  have i1 := Eo_int P h hT σ S0.le t0.le t1 kt gr_one o z
  have i2 := Eo_int P h hT 0 S0.le t0.le t1 kt gr_one o z
  obtain ⟨D, hD'⟩ : ∃ D, D = ∫ c, (Ew L σ (xn α T t k (ex o c)) (fun _ => 1) z - Ew L 0 (xn α T t k (ex o c)) (fun _ => 1) z -
      t ^ 3 * (θ * U c)) ∂seqL P := ⟨_, rfl⟩
  have bD : |D| ≤ ε / 2 * t ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := seqL P) (C := ε / 2 * t ^ 2)
        (f := fun c => Ew L σ (xn α T t k (ex o c)) (fun _ => 1) z -
      Ew L 0 (xn α T t k (ex o c)) (fun _ => 1) z - t ^ 3 * (θ * U c)) (.of_forall b)
    rw [probReal_univ, mul_one] at this
    rw [hD']; exact this
  have eD : Eo L α T P σ t k o (fun _ => 1) z - Eo L α T P 0 t k o (fun _ => 1) z = D + t ^ 3 * (θ * ∫ c, U c ∂seqL P) := by
    have i3 : Integrable (fun c => Ew L σ (xn α T t k (ex o c)) (fun _ => 1) z - Ew L 0 (xn α T t k (ex o c)) (fun _ => 1) z)
        (seqL P) := i1.sub i2
    rw [hD', integral_sub i3 ((iU.const_mul θ).const_mul _), integral_sub i1 i2, integral_const_mul, integral_const_mul, Eo,
        Eo]; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ c, U c ∂seqL P := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ i ∈ Finset.range k, s i := ⟨_, rfl⟩
  have h2' : |t * Z - (L z.1 - L (fl L (k * t) z).1)| ≤ ε / (4 * (Θ * |κ| + 1)) := by rw [hZ, hs]; exact h2
  obtain ⟨V, hV⟩ : ∃ V, V = L z.1 - L (fl L (k * t) z).1 := ⟨_, rfl⟩
  rw [← hY, ← hZ] at mU
  rw [← hV] at h2' ⊢
  rw [eD, ← hY]
  have e3 : D + t ^ 3 * (θ * Y) - t ^ 2 * (θ * κ * V) = D + t ^ 2 * (θ * (Y - κ * Z) * t) + t ^ 2 * (θ * κ * (t * Z - V)) := by
    ring
  rw [e3]
  have k1 : |t ^ 2 * (θ * (Y - κ * Z) * t)| ≤ t ^ 2 * (ε / 4) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t), abs_mul, abs_mul, abs_of_nonneg θ0, abs_of_pos t0]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) (sq_nonneg t)
    exact mul_le_mul_of_nonneg_right (mul_le_mul θ1 mU (abs_nonneg _) Θ0) t0.le
  have k2 : |t ^ 2 * (θ * κ * (t * Z - V))| ≤ t ^ 2 * (ε / 4) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t), abs_mul, abs_mul, abs_of_nonneg θ0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    calc θ * |κ| * |t * Z - V| ≤ Θ * |κ| * (ε / (4 * (Θ * |κ| + 1))) :=
           mul_le_mul (mul_le_mul_of_nonneg_right θ1 (abs_nonneg _)) h2' (abs_nonneg _) (by positivity)
      _ = ε / 4 * (Θ * |κ| / (Θ * |κ| + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add bD k1)) k2).trans (le_of_eq (by ring)))

/-- The growth of the noise share. -/
theorem noise_grow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg : ℝ} (S0 : 0 ≤ S)
    (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ (o : Option J) (k : ℕ),
        k * t ≤ S → ∀ z : Phase E,
      |Eo L α T P σ t k o (fun _ => 1) z - Eo L α T P 0 t k o (fun _ => 1) z| ≤ t ^ 2 * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨A, B, A0, B0, H⟩ := dens_grow (α := α) (T := T) h hD hT S0 Sg0
  refine ⟨2 * A, B, by positivity, B0, fun σ σ0 σ1 t t0 t1 o k kt z => ?_⟩
  have i1 := Eo_int P h hT σ S0 t0 t1 kt gr_one o z
  have i2 := Eo_int P h hT 0 S0 t0 t1 kt gr_one o z
  have b : ∀ c : ℕ → J, ‖Ew L σ (xn α T t k (ex o c)) (fun _ => 1) z - Ew L 0 (xn α T t k (ex o c)) (fun _ => 1) z‖ ≤
      t ^ 2 * (2 * A * exp (B * ‖z.1‖)) := fun c => by
    have a1 := H σ σ0 σ1 t t0 t1 k (ex o c) kt z
    have a2 := H 0 le_rfl Sg0 t t0 t1 k (ex o c) kt z
    have e2 : ∀ A B : ℝ, A - B = (A - 1) - (B - 1) := fun A B => by ring
    rw [Real.norm_eq_abs, e2]
    exact (abs_sub _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))
  rw [Eo, Eo, ← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := seqL P) (.of_forall b)
  rwa [probReal_univ, mul_one] at this

end RTS.NmixShift
