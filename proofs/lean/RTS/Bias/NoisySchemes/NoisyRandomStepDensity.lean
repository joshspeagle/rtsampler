import RTS.Bias.NoisySchemes.NoisyRandomStepMinorization
import RTS.Bias.RandomLength.MixedSchemeBias

/-!
# The density and the adjoint of the chain with noisy scores and random steps (paper: `prop:noisy-scheme`, compare
`prop:gc-source`)

`Ec` is the mean over the choices of the steps of the averages over the noise. `dens_x`: the density of `π T` is `1 + h² q +
o(h²)`, uniformly on bounded sets and for bounded noise levels, where `q` is the mean of the sources of the steps plus the
source of the noise with the constant `κ̄` (`qx`). `adj_x`: the adjoint of the chain on a continuous function converges to
the chain with exact trajectories.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixLimit

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord BiasPot BiasErgodic
open NmixWord NmixMerge NmixLocal NmixNear NmixSum NmixChain
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one nsrc along_one pw along int_cont)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ} {α : J → ℝ} {T : J → List Sub} (P : Measure J) [IsProbabilityMeasure P]

/-- The mean over the choices of the averages over the noise. -/
noncomputable def Ec (L : E → ℝ) (α : J → ℝ) (T : J → List Sub) (P : Measure J) [IsProbabilityMeasure P] (σ t : ℝ) (n : ℕ)
    (f : Phase E → ℝ)
    (z : Phase E) : ℝ := ∫ c, Ew L σ (xn α T t n c) f z ∂seqL P

theorem Ec_bd (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) {S Sg B : ℝ} (S0 : 0 ≤ S) (B0 : 0 ≤ B) :
    ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧ ∀ σ, |σ| ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ n : ℕ, n * t ≤ S → ∀ f : Phase E → ℝ,
        Measurable f → ∀ A,
      (∀ z, |f z| ≤ A * exp (B * ‖z.1‖)) → ∀ z : Phase E,
        (∀ c, |Ew L σ (xn α T t n c) f z| ≤ A * (A' * exp (B' * ‖z.1‖))) ∧
            |Ec L α T P σ t n f z| ≤ A * (A' * exp (B' * ‖z.1‖)) := by
  obtain ⟨A', B', A0, B0', H⟩ := Ew_bd h (S := S + 1) (Sg := Sg) (by linarith) B0
  refine ⟨A', B', A0, B0', fun σ hσ t t0 t1 n nt f mf A hf z => ?_⟩
  have h1 := fun c => (H σ hσ _ (xn_ad (α := α) (T := T) hT t0 t1 nt c) f mf A hf z).2
  refine ⟨h1, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := seqL P) (f := fun c => Ew L σ (xn α T t n c) f z) (.of_forall h1)
  rwa [probReal_univ, mul_one] at this

theorem Ec_int (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {S t : ℝ} (S0 : 0 ≤ S) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {n : ℕ}
    (nt : n * t ≤ S) {f : Phase E → ℝ} (gf : Gr f) (z : Phase E) :
        Integrable (fun c => Ew L σ (xn α T t n c) f z) (seqL P) := by
  obtain ⟨mf, A, B, A0, B0, hf⟩ := id gf
  obtain ⟨A', B', -, -, H⟩ := Ec_bd P (α := α) (T := T) h hT (Sg := |σ|) S0 B0
  exact Integrable.of_bound ((Ew_meas h hT σ t0 t1 nt gf).comp (measurable_prodMk_right (y := z))).aestronglyMeasurable _
    (.of_forall (H σ le_rfl t t0 t1 n nt f mf A hf z).1)

theorem Ec_gr (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (σ : ℝ) {S t : ℝ} (S0 : 0 ≤ S) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {n : ℕ}
    (nt : n * t ≤ S) {f : Phase E → ℝ} (gf : Gr f) : Gr (Ec L α T P σ t n f) := by
  obtain ⟨mf, A, B, A0, B0, hf⟩ := id gf
  obtain ⟨A', B', A0', B0', H⟩ := Ec_bd P (α := α) (T := T) h hT (Sg := |σ|) S0 B0
  refine ⟨?_, A * A', B', by positivity, B0', fun z => by rw [mul_assoc]; exact (H σ le_rfl t t0 t1 n nt f mf A hf z).2⟩
  have m0 := Ew_meas (L := L) h hT σ t0 t1 nt gf
  have m1 := m0.comp (measurable_swap (α := Phase E) (β := ℕ → J))
  have m2 := (m1.stronglyMeasurable.integral_prod_right' (ν := seqL P)).measurable
  exact m2

/-- **The means of a continuous function** converge to its values along the flow. -/
theorem Ec_avg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S R Sg : ℝ} (S0 : 0 < S)
    (R0 : 0 ≤ R) (Sg0 : 0 ≤ Sg) {f : Phase E → ℝ} (cf : Continuous f) (gf : Gr f) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ n ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Ec L α T P σ (S / K) n f z - f (fl L (n * (S / K)) z)| ≤ ε := by
  filter_upwards
      [(tend_step S0).eventually ev_unit, (tend_step S0).eventually (avg_traj (α := α) (T := T) h hD hT S0.le R0 Sg0 cf gf ε0),
    eventually_gt_atTop 0] with K ht H K0 σ σ0 σ1 n hn z hz
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have nt : (n : ℝ) * (S / K) ≤ S := by
    have h1 : (n : ℝ) ≤ K := by exact_mod_cast hn
    calc (n : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right h1 ht.1.le
      _ = S := by field_simp
  have i := Ec_int P h hT σ S0.le ht.1.le ht.2 nt gf z
  have e : Ec L α T P σ (S / K) n f z - f (fl L (n * (S / K)) z) =
      ∫ c, (Ew L σ (xn α T (S / K) n c) f z - f (fl L (n * (S / K)) z)) ∂seqL P := by
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := seqL P) (C := ε)
    (f := fun c => Ew L σ (xn α T (S / K) n c) f z - f (fl L (n * (S / K)) z)) (.of_forall fun c => (H σ σ0 σ1 n c nt z hz).1)
  rwa [probReal_univ, mul_one] at this

/-- **The mean weight** to second order. -/
theorem Ec_dens (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg R : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ n ≤ K, ∀ z : Phase E,
        ‖z.1‖ ≤ R →
      |(Ec L α T P σ (S / K) n (fun _ => 1) z - 1) / (S / K) ^ 2 - Vt α T P L (n * (S / K)) σ z| ≤ ε := by
  filter_upwards [(tend_step S0).eventually ev_unit, dens_lim P (α := α) (T := T) h hD hT S0 Sg0 R0 ε0, eventually_gt_atTop 0]
    with K ht H K0 σ σ0 σ1 n hn z hz
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have nt : (n : ℝ) * (S / K) ≤ S := by
    have h1 : (n : ℝ) ≤ K := by exact_mod_cast hn
    calc (n : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right h1 ht.1.le
      _ = S := by field_simp
  have i := Ec_int P h hT σ S0.le ht.1.le ht.2 nt gr_one z
  have e : Ec L α T P σ (S / K) n (fun _ => 1) z - 1 = ∫ c, (Ew L σ (xn α T (S / K) n c) (fun _ => 1) z - 1) ∂seqL P := by
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  rw [e]
  exact H σ σ0 σ1 n hn z hz

/-- The growth of the mean weights. -/
theorem Ec_grow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg : ℝ} (S0 : 0 ≤ S)
    (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ n : ℕ, n * t ≤ S → ∀ z : Phase E,
      |Ec L α T P σ t n (fun _ => 1) z - 1| ≤ t ^ 2 * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨A, B, A0, B0, H⟩ := dens_grow (α := α) (T := T) h hD hT S0 Sg0
  refine ⟨A, B, A0, B0, fun σ σ0 σ1 t t0 t1 n nt z => ?_⟩
  have i := Ec_int P h hT σ S0 t0 t1 nt gr_one z
  have e : Ec L α T P σ t n (fun _ => 1) z - 1 = ∫ c, (Ew L σ (xn α T t n c) (fun _ => 1) z - 1) ∂seqL P := by
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := seqL P) (f := fun c => Ew L σ (xn α T t n c) (fun _ => 1) z - 1)
    (.of_forall fun c => H σ σ0 σ1 t t0 t1 n c nt z)
  rwa [probReal_univ, mul_one] at this

/-! ### The coefficient of `h²` -/

/-- The source of the leading bias: the mean of the sources of the steps and the source of the noise. -/
noncomputable def qx (α : J → ℝ) (T : J → List Sub) (P : Measure J) (L : E → ℝ) (S σ : ℝ) (x : E) : ℝ :=
  ∑ j, P.real {j} * src L (fw (α j) (T j)) S x + nn⁻¹ * σ ^ 2 / 12 * kb α T P * nsrc L S (fun _ => 1) x

theorem Vt_cont (h : Tame L m b M Γ γ) (S σ : ℝ) : Continuous (Vt α T P L S σ) := by
  have cL := h.smooth.continuous
  exact (continuous_finsetSum _ fun j _ => continuous_const.mul (((phi_cont h _).comp (cont_fl h S)).sub (phi_cont h _))).add
    (continuous_const.mul ((cL.comp continuous_fst).sub (cL.comp (continuous_fst.comp (cont_fl h S)))))

theorem Vt_mean [Nontrivial E] (h : Tame L m b M Γ γ) (S σ : ℝ) (x : E) : ∫ u,
    Vt α T P L S σ (x, u) ∂unif E = qx α T P L S σ x := by
  have cL := h.smooth.continuous
  have i1 : ∀ j, Integrable (fun u : Dir E => ph L (fw (α j) (T j)) (fl L S (x, u)) - ph L (fw (α j) (T j)) (x, u)) (unif E) :=
      fun j =>
    int_cont (((phi_cont h _).comp (cont_fl h S)).sub (phi_cont h _)) x
  have i2 : Integrable (fun u : Dir E => L x - L (fl L S (x, u)).1) (unif E) :=
    int_cont (f := fun z => L z.1 - L (fl L S z).1)
        ((cL.comp continuous_fst).sub (cL.comp (continuous_fst.comp (cont_fl h S)))) x
  have e : ∀ u : Dir E, along L S (pw L fun _ => 1) (x, u) = L x - L (fl L S (x, u)).1 := fun u => along_one h S (x, u)
  simp only [Vt, qx, nsrc, e]
  rw [integral_add (integrable_finsetSum _ fun j _ => (i1 j).const_mul _) (i2.const_mul _),
      integral_finsetSum _ fun j _ => (i1 j).const_mul _,
    integral_const_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem qx_growth [Nontrivial E] (h : Tame L m b M Γ γ) {S Sg lam : ℝ} (S0 : 0 ≤ S) (l0 : 0 < lam) :
    ∃ A, 0 ≤ A ∧ ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ x, |qx α T P L S σ x| ≤ A * wt lam x := by
  choose A A0 hA using fun j => src_growth h (fw (α j) (T j)) S0 l0
  obtain ⟨B, B0, hB⟩ := BiasExp.nsrc_growth h S0 l0 (g := fun _ => 1) continuous_const (G := 1) (fun _ => by simp)
  obtain ⟨X, hX⟩ : ∃ X, X = nn⁻¹ * Sg ^ 2 / 12 * |kb α T P| := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨∑ j, P.real {j} * A j + X * B, add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (A0 j).le)
      (by positivity),
    fun σ σ0 σ1 x => ?_⟩
  have w0 := (wt_pos lam x).le
  rw [qx, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA j x) measureReal_nonneg
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * σ ^ 2 / 12), mul_assoc X]
    have h4 : σ ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ σ0 σ1 2
    refine mul_le_mul ?_ (hB x) (abs_nonneg _) X0
    rw [hX]; gcongr

/-! ### The density and the adjoint of the chain -/

variable [Nontrivial E]

/-- Two functions that differ by at most `ε` have means that differ by at most `ε`. -/
theorem int_close {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F G : X → ℝ} (iF : Integrable F μ)
    (iG : Integrable G μ)
    {ε : ℝ} (H : ∀ x, |F x - G x| ≤ ε) : |∫ x, F x ∂μ - ∫ x, G x ∂μ| ≤ ε := by
  rw [← integral_sub iF iG]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => F x - G x) (.of_forall H)
  rwa [probReal_univ, mul_one] at this

/-- The density is the mean over the direction of the mean weight. -/
theorem dn_x (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) {S : ℝ} (S0 : 0 ≤ S) {K : ℕ} (K0 : 0 < K) (KS : S ≤ K) (σ : ℝ)
    (x : E) :
    dn (nu E P) (xW L α T S K σ) x = ∫ u, Ec L α T P σ (S / K) K (fun _ => 1) (x, u) ∂unif E := by
  obtain ⟨A', B', -, -, H⟩ := mean_x P (α := α) (T := T) h hT (Sg := |σ|) S0 le_rfl
  have := (H σ le_rfl K K0 KS (fun _ => 1) measurable_const 1 zero_le_one (fun z => by simp) x).2.2
  simp only [one_mul] at this
  exact this

/-- **The density of `π T`** to second order. -/
theorem dens_x (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg R : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ x : E, ‖x‖ ≤ R →
      |(dn (nu E P) (xW L α T S K σ) x - 1) / (S / K) ^ 2 - qx α T P L S σ x| ≤ ε := by
  filter_upwards [(tend_step S0).eventually ev_unit, Ec_dens P (α := α) (T := T) h hD hT S0 Sg0 R0 ε0, eventually_gt_atTop 0]
    with K ht H K0 σ σ0 σ1 x hx
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KS : S ≤ K := (div_le_one K0').mp ht.2
  have eS : (K : ℝ) * (S / K) = S := by field_simp
  have i := (BiasExp.gr_dir (Ec_gr P h hT σ S0.le ht.1.le ht.2 eS.le gr_one) x).2
  have i2 : Integrable (fun u : Dir E => (Ec L α T P σ (S / K) K (fun _ => 1) (x, u) - 1) / (S / K) ^ 2) (unif E) :=
    (i.sub (integrable_const _)).div_const _
  have e : (dn (nu E P) (xW L α T S K σ) x - 1) / (S / K) ^ 2 =
      ∫ u, (Ec L α T P σ (S / K) K (fun _ => 1) (x, u) - 1) / (S / K) ^ 2 ∂unif E := by
    rw [dn_x P h hT S0.le K0 KS, integral_div, integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e, ← Vt_mean P h S σ x]
  refine int_close i2 (int_cont (Vt_cont P h S σ) x) fun u => ?_
  have := H σ σ0 σ1 K le_rfl (x, u) hx
  rwa [eS] at this

theorem dens_grow_x (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ x : E,
      |(dn (nu E P) (xW L α T S K σ) x - 1) / (S / K) ^ 2| ≤ A * exp (B * ‖x‖) := by
  obtain ⟨A, B, A0, B0, H⟩ := Ec_grow P (α := α) (T := T) h hD hT S0.le Sg0
  refine ⟨A, B, A0, B0, ?_⟩
  filter_upwards [(tend_step S0).eventually ev_unit, eventually_gt_atTop 0] with K ht K0 σ σ0 σ1 x
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KS : S ≤ K := (div_le_one K0').mp ht.2
  have eS : (K : ℝ) * (S / K) = S := by field_simp
  have t2 : 0 < (S / K : ℝ) ^ 2 := pow_pos ht.1 2
  have i := (BiasExp.gr_dir (Ec_gr P h hT σ S0.le ht.1.le ht.2 eS.le gr_one) x).2
  rw [abs_div, abs_of_pos t2, div_le_iff₀ t2, dn_x P h hT S0.le K0 KS]
  have := int_close (G := fun _ => (1 : ℝ)) (ε := (S / K) ^ 2 * (A * exp (B * ‖x‖))) i (integrable_const _) fun u =>
    H σ σ0 σ1 _ ht.1.le ht.2 K eS.le (x, u)
  rw [integral_const, probReal_univ, one_smul] at this
  exact this.trans (le_of_eq (by ring))

/-- The adjoint is the mean over the direction of the weighted means. -/
theorem adj_mean (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) {S : ℝ} (S0 : 0 ≤ S) {K : ℕ} (K0 : 0 < K) (KS : S ≤ K)
    (σ : ℝ)
    {a : E → ℝ} (ma : Measurable a) {A lam : ℝ} (A0 : 0 ≤ A) (l0 : 0 ≤ lam) (ha : ∀ x, |a x| ≤ A * wt lam x) (x : E) :
    Integrable (fun θ => a (xF L α T S K σ (x, θ)) * exp (-xW L α T S K σ (x, θ))) (nu E P) ∧
      adj (nu E P) (xF L α T S K σ) (xW L α T S K σ) a x = ∫ u, Ec L α T P σ (S / K) K (fun z => a z.1) (x, u) ∂unif E := by
  obtain ⟨A', B', -, -, H⟩ := mean_x P (α := α) (T := T) h hT (Sg := |σ|) S0 l0
  exact (H σ le_rfl K K0 KS (fun z => a z.1) (ma.comp measurable_fst) A A0 (fun z => ha z.1) x).2

/-- **The adjoint on a continuous function** converges to the chain with exact trajectories. -/
theorem adj_x (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {S Sg R : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (R0 : 0 ≤ R) {a : E → ℝ} (ca : Continuous a) {A lam : ℝ} (A0 : 0 ≤ A) (l0 : 0 ≤ lam)
        (ha : ∀ x, |a x| ≤ A * wt lam x) {ε : ℝ}
    (ε0 : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ x : E, ‖x‖ ≤ R →
      |adj (nu E P) (xF L α T S K σ) (xW L α T S K σ) a x - ∫ y, a y ∂Pk L S x| ≤ ε := by
  have gf : Gr fun z : Phase E => a z.1 := BiasNoise.gr_fst ca.measurable l0 ha
  filter_upwards [(tend_step S0).eventually ev_unit, Ec_avg P (α := α) (T := T) h hD hT S0 R0 Sg0 (ca.comp continuous_fst) gf
      ε0,
    eventually_gt_atTop 0] with K ht H K0 σ σ0 σ1 x hx
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KS : S ≤ K := (div_le_one K0').mp ht.2
  have eS : (K : ℝ) * (S / K) = S := by field_simp
  rw [(adj_mean P h hT S0.le K0 KS σ ca.measurable A0 l0 ha x).2, int_Pk h S ca.measurable x]
  refine int_close (BiasExp.gr_dir (Ec_gr P h hT σ S0.le ht.1.le ht.2 eS.le gf) x).2
    (int_cont (f := fun z => a (fl L S z).1) (ca.comp (continuous_fst.comp (cont_fl h S))) x) fun u => ?_
  have := H σ σ0 σ1 K le_rfl (x, u) hx
  rw [eS] at this
  exact this

theorem adj_grow (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) {S Sg A lam : ℝ} (S0 : 0 < S) (l0 : 0 ≤ lam) (A0 : 0 ≤ A) :
    ∃ A₂ B₂ : ℝ, 0 ≤ A₂ ∧ 0 ≤ B₂ ∧ ∀ᶠ K : ℕ in atTop, ∀ σ, |σ| ≤ Sg → ∀ a : E → ℝ, Measurable a → (∀ x, |a x| ≤ A * wt lam x) →
        ∀ x : E,
      |adj (nu E P) (xF L α T S K σ) (xW L α T S K σ) a x| ≤ A₂ * exp (B₂ * ‖x‖) := by
  obtain ⟨A', B', A0', B0', H⟩ := Ec_bd P (α := α) (T := T) h hT (Sg := Sg) S0.le l0
  refine ⟨A * A', B', by positivity, B0', ?_⟩
  filter_upwards [(tend_step S0).eventually ev_unit, eventually_gt_atTop 0] with K ht K0 σ hσ a ma ha x
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KS : S ≤ K := (div_le_one K0').mp ht.2
  have eS : (K : ℝ) * (S / K) = S := by field_simp
  rw [(adj_mean P h hT S0.le K0 KS σ ma A0 l0 ha x).2]
  have := norm_integral_le_of_norm_le_const (μ := unif E) (C := A * (A' * exp (B' * ‖x‖)))
      (f := fun u => Ec L α T P σ (S / K) K (fun z => a z.1) (x, u))
    (.of_forall fun u =>
        (H σ hσ _ ht.1.le ht.2 K eS.le (fun z => a z.1) (ma.comp measurable_fst) A (fun z => ha z.1) (x, u)).2)
  rw [probReal_univ, mul_one] at this
  exact this.trans (le_of_eq (by ring))

end RTS.NmixLimit
