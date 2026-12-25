import RTS.Bias.BiasRemarks.RefreshedChainRemarks
import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# Functions whose derivatives grow at most exponentially (paper: `thm:clean-general`)

* `Gx n f`: `f : E → W` is of class `C^n` and its derivatives up to the order `n` are bounded by `A e^{B|x|}`.
* `Gr n g`: the same for a function `g(x, v)` of the position and the velocity, for velocities of length at most one.
* `lie_growth`, `lie_pos`: the derivatives of such functions along the flow have the same kind of bound.
* `score_two`, `score_of`: the score of a regular target, and of a target whose derivatives grow at most exponentially.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff

namespace RTS.GapGrow

open Sampler FlowMap BiasTame
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is of class `C^n`, and its derivatives up to the order `n` grow at most exponentially. -/
def Gx (n : ℕ) (f : E → W) : Prop :=
  ContDiff ℝ n f ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * exp (B * ‖x‖)

/-- The same for functions of the position and the velocity, for velocities of length at most one. -/
def Gr (n : ℕ) (g : E × E → W) : Prop :=
  ContDiff ℝ n g ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ k ≤ n, ∀ z : E × E, ‖z.2‖ ≤ 1 → ‖iteratedFDeriv ℝ k g z‖ ≤ A * exp (B * ‖z.1‖)

theorem Gr.mono {n k : ℕ} (hk : k ≤ n) {g : E × E → W} (h : Gr n g) : Gr k g := by
  obtain ⟨c, A, B, A0, B0, H⟩ := h
  exact ⟨c.of_le (by exact_mod_cast hk), A, B, A0, B0, fun j hj => H j (hj.trans hk)⟩

theorem Gx.mono {n k : ℕ} (hk : k ≤ n) {g : E → W} (h : Gx n g) : Gx k g := by
  obtain ⟨c, A, B, A0, B0, H⟩ := h
  exact ⟨c.of_le (by exact_mod_cast hk), A, B, A0, B0, fun j hj => H j (hj.trans hk)⟩

theorem Gr.bound {n : ℕ} {g : E × E → W} (h : Gr n g) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : E × E, ‖z.2‖ ≤ 1 → ‖g z‖ ≤ A * exp (B * ‖z.1‖) := by
  obtain ⟨-, A, B, A0, B0, H⟩ := h
  exact ⟨A, B, A0, B0, fun z hz => by have := H 0 (Nat.zero_le _) z hz; rwa [norm_iteratedFDeriv_zero] at this⟩

theorem Gx.bound {n : ℕ} {g : E → W} (h : Gx n g) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ A * exp (B * ‖x‖) := by
  obtain ⟨-, A, B, A0, B0, H⟩ := h
  exact ⟨A, B, A0, B0, fun x => by have := H 0 (Nat.zero_le _) x; rwa [norm_iteratedFDeriv_zero] at this⟩

theorem Gr.bilin {n : ℕ} (T : V →L[ℝ] W →L[ℝ] G) {f : E × E → V} {g : E × E → W} (hf : Gr n f) (hg : Gr n g) : Gr n fun z => T (f z) (g z) := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  obtain ⟨cg, A', B', A0', B0', H'⟩ := hg
  refine ⟨(T.contDiff.comp cf).clm_apply cg, ‖T‖ * (2 ^ n * (A * A')), B + B', by positivity, by positivity, fun k hk z hz => ?_⟩
  refine (T.norm_iteratedFDeriv_le_of_bilinear cf cg z (n := k) (by exact_mod_cast hk)).trans ?_
  have s : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (k - i) g z‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * A' * exp ((B + B') * ‖z.1‖)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := H i (hi'.trans hk) z hz
    have h2 := H' (k - i) ((Nat.sub_le _ _).trans hk) z hz
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc _ ≤ (A * exp (B * ‖z.1‖)) * (A' * exp (B' * ‖z.1‖)) := by gcongr
      _ = _ := by rw [add_mul, exp_add]; ring
  rw [← Finset.sum_mul] at s
  have c : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  rw [c] at s
  have p : (2:ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  calc _ ≤ ‖T‖ * (2 ^ k * (A * A' * exp ((B + B') * ‖z.1‖))) := by gcongr
    _ ≤ ‖T‖ * (2 ^ n * (A * A' * exp ((B + B') * ‖z.1‖))) := by gcongr
    _ = _ := by ring

theorem Gr.clm {n : ℕ} (T : V →L[ℝ] W) {f : E × E → V} (hf : Gr n f) : Gr n fun z => T (f z) := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  refine ⟨T.contDiff.comp cf, ‖T‖ * A, B, by positivity, B0, fun k hk z hz => ?_⟩
  refine (T.norm_iteratedFDeriv_comp_left (n := k) cf.contDiffAt (by exact_mod_cast hk)).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (H k hk z hz) (norm_nonneg _)

theorem Gr.add {n : ℕ} {f g : E × E → W} (hf : Gr n f) (hg : Gr n g) : Gr n fun z => f z + g z := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  obtain ⟨cg, A', B', A0', B0', H'⟩ := hg
  refine ⟨cf.add cg, A + A', B + B', by positivity, by positivity, fun k hk z hz => ?_⟩
  have e : iteratedFDeriv ℝ k (fun z => f z + g z) z = iteratedFDeriv ℝ k f z + iteratedFDeriv ℝ k g z :=
    iteratedFDeriv_add_apply (cf.contDiffAt.of_le (by exact_mod_cast hk)) (cg.contDiffAt.of_le (by exact_mod_cast hk))
  rw [e]
  have e1 : exp (B * ‖z.1‖) ≤ exp ((B + B') * ‖z.1‖) := exp_le_exp.mpr (by gcongr; linarith)
  have e2 : exp (B' * ‖z.1‖) ≤ exp ((B + B') * ‖z.1‖) := exp_le_exp.mpr (by gcongr; linarith)
  calc _ ≤ A * exp (B * ‖z.1‖) + A' * exp (B' * ‖z.1‖) := (norm_add_le _ _).trans (add_le_add (H k hk z hz) (H' k hk z hz))
    _ ≤ A * exp ((B + B') * ‖z.1‖) + A' * exp ((B + B') * ‖z.1‖) := by gcongr
    _ = _ := by ring

theorem Gr.smul_const {n : ℕ} (c : ℝ) {f : E × E → W} (hf : Gr n f) : Gr n fun z => c • f z := hf.clm (c • ContinuousLinearMap.id ℝ W)

theorem Gr.sub {n : ℕ} {f g : E × E → W} (hf : Gr n f) (hg : Gr n g) : Gr n fun z => f z - g z := by
  have := hf.add (hg.smul_const (-1))
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using this

theorem Gr.fder {n : ℕ} {f : E × E → W} (hf : Gr (n + 1) f) : Gr n (fderiv ℝ f) := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  refine ⟨cf.fderiv_right (by push_cast; exact le_rfl), A, B, A0, B0, fun k hk z hz => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]; exact H (k + 1) (by omega) z hz

theorem Gx.fder {n : ℕ} {f : E → W} (hf : Gx (n + 1) f) : Gx n (fderiv ℝ f) := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  refine ⟨cf.fderiv_right (by push_cast; exact le_rfl), A, B, A0, B0, fun k hk z => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]; exact H (k + 1) (by omega) z

theorem Gx.clm {n : ℕ} (T : V →L[ℝ] W) {f : E → V} (hf : Gx n f) : Gx n fun z => T (f z) := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  refine ⟨T.contDiff.comp cf, ‖T‖ * A, B, by positivity, B0, fun k hk z => ?_⟩
  refine (T.norm_iteratedFDeriv_comp_left (n := k) cf.contDiffAt (by exact_mod_cast hk)).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (H k hk z) (norm_nonneg _)

theorem Gx.smul_const {n : ℕ} (c : ℝ) {f : E → W} (hf : Gx n f) : Gx n fun z => c • f z := hf.clm (c • ContinuousLinearMap.id ℝ W)

/-- A function of the position as a function on the phase space. -/
theorem Gx.fst {n : ℕ} {f : E → W} (hf : Gx n f) : Gr n fun z : E × E => f z.1 := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  refine ⟨cf.comp contDiff_fst, A, B, A0, B0, fun k hk z _ => ?_⟩
  have e := (ContinuousLinearMap.fst ℝ E E).iteratedFDeriv_comp_right cf z (i := k) (by exact_mod_cast hk)
  change ‖iteratedFDeriv ℝ k (f ∘ ⇑(ContinuousLinearMap.fst ℝ E E)) z‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have p : ∏ _i : Fin k, ‖ContinuousLinearMap.fst ℝ E E‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (by positivity) (ContinuousLinearMap.norm_fst_le ℝ E E)
  calc _ ≤ ‖iteratedFDeriv ℝ k f z.1‖ * 1 := by gcongr; exact le_rfl
    _ ≤ _ := by rw [mul_one]; exact H k hk z.1

/-- The velocity. -/
theorem Gr.snd (n : ℕ) : Gr n (Prod.snd : E × E → E) := by
  refine ⟨contDiff_snd, 1, 0, zero_le_one, le_rfl, fun k _ z hz => ?_⟩
  rw [zero_mul, exp_zero, mul_one]
  rcases k with _ | k
  · rwa [norm_iteratedFDeriv_zero]
  · rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (Prod.snd : E × E → E) = fun _ => ContinuousLinearMap.snd ℝ E E := by funext z; exact fderiv_snd
    rw [e]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_snd_le ℝ E E
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem Gr.pair {n : ℕ} {f : E × E → V} {g : E × E → W} (hf : Gr n f) (hg : Gr n g) : Gr n fun z => (f z, g z) := by
  have := (hf.clm (ContinuousLinearMap.inl ℝ V W)).add (hg.clm (ContinuousLinearMap.inr ℝ V W))
  simpa using this

theorem Gr.inner {n : ℕ} {f g : E × E → E} (hf : Gr n f) (hg : Gr n g) : Gr n fun z => ⟪f z, g z⟫ := hf.bilin (innerSL ℝ) hg

theorem Gr.smul {n : ℕ} {f : E × E → ℝ} {g : E × E → W} (hf : Gr n f) (hg : Gr n g) : Gr n fun z => f z • g z :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem Gr.app {n : ℕ} {f : E × E → V →L[ℝ] W} {g : E × E → V} (hf : Gr n f) (hg : Gr n g) : Gr n fun z => f z (g z) :=
  hf.bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hg

theorem Gr.tang {n : ℕ} {F : E → E} (hF : Gx n F) : Gr n fun z : E × E => tang (F z.1) z.2 :=
  hF.fst.sub (((Gr.snd n).inner hF.fst).smul (Gr.snd n))

/-- The vector field. -/
theorem Gr.field {n : ℕ} {F : E → E} (hF : Gx n F) : Gr n (field F) := (Gr.snd n).pair (Gr.tang hF)

/-- Derivatives along the flow. -/
theorem lie_growth {n : ℕ} {F : E → E} (hF : Gx n F) {g : E × E → ℝ} (hg : Gr (n + 1) g) : ∀ k ≤ n + 1, Gr (n + 1 - k) (lieN F g k)
  | 0, _ => hg
  | k + 1, hk => by
    have ih := lie_growth hF hg k (by omega)
    have e : n + 1 - k = n + 1 - (k + 1) + 1 := by omega
    rw [e] at ih
    exact ih.fder.app ((Gr.field hF).mono (by omega))

theorem lie_shift (F : E → E) (g : E × E → ℝ) (k : ℕ) : lieN F g (k + 1) = lieN F (lieN F g 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z
    change fderiv ℝ (lieN F g (k + 1)) z (FlowMap.field F z) = fderiv ℝ (lieN F (lieN F g 1) k) z (FlowMap.field F z)
    rw [ih]

theorem lie_one {F : E → E} {ψ : E → ℝ} (hψ : Differentiable ℝ ψ) : lieN F (fun p => ψ p.1) 1 = fun z => fderiv ℝ ψ z.1 z.2 := by
  funext p
  have h : HasFDerivAt (fun p : E × E => ψ p.1) ((fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ E E)) p := (hψ p.1).hasFDerivAt.comp p hasFDerivAt_fst
  change fderiv ℝ (fun p : E × E => ψ p.1) p (FlowMap.field F p) = _
  rw [h.fderiv]; rfl

/-- Derivatives along the flow of a function of the position. The first derivative does not involve the score. -/
theorem lie_pos {n : ℕ} {F : E → E} (hF : Gx n F) {ψ : E → ℝ} (hψ : Gx (n + 2) ψ) : ∀ k ≤ n + 2, Gr (n + 2 - k) (lieN F (fun p => ψ p.1) k)
  | 0, _ => hψ.fst
  | k + 1, hk => by
    have h1 : Gr (n + 1) (lieN F (fun p => ψ p.1) 1) := by
      rw [lie_one (hψ.1.differentiable (by exact_mod_cast (show n + 2 ≠ 0 by omega)))]
      exact (hψ.fder.fst).app (Gr.snd _)
    rw [lie_shift]
    have := lie_growth hF h1 k (by omega)
    have e : n + 2 - (k + 1) = n + 1 - k := by omega
    rwa [e]

/-! ### Functions of the position: products, sums and polynomials -/

theorem Gx.bilin {n : ℕ} (T : V →L[ℝ] W →L[ℝ] G) {f : E → V} {g : E → W} (hf : Gx n f) (hg : Gx n g) : Gx n fun z => T (f z) (g z) := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  obtain ⟨cg, A', B', A0', B0', H'⟩ := hg
  refine ⟨(T.contDiff.comp cf).clm_apply cg, ‖T‖ * (2 ^ n * (A * A')), B + B', by positivity, by positivity, fun k hk z => ?_⟩
  refine (T.norm_iteratedFDeriv_le_of_bilinear cf cg z (n := k) (by exact_mod_cast hk)).trans ?_
  have s : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (k - i) g z‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * A' * exp ((B + B') * ‖z‖)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := H i (hi'.trans hk) z
    have h2 := H' (k - i) ((Nat.sub_le _ _).trans hk) z
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc _ ≤ (A * exp (B * ‖z‖)) * (A' * exp (B' * ‖z‖)) := by gcongr
      _ = _ := by rw [add_mul, exp_add]; ring
  rw [← Finset.sum_mul] at s
  have c : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  rw [c] at s
  have p : (2:ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  calc _ ≤ ‖T‖ * (2 ^ k * (A * A' * exp ((B + B') * ‖z‖))) := by gcongr
    _ ≤ ‖T‖ * (2 ^ n * (A * A' * exp ((B + B') * ‖z‖))) := by gcongr
    _ = _ := by ring

theorem Gx.const (n : ℕ) (c : W) : Gx n fun _ : E => c := by
  refine ⟨contDiff_const, ‖c‖, 0, norm_nonneg _, le_rfl, fun k _ x => ?_⟩
  rw [zero_mul, exp_zero, mul_one]
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem Gx.id (n : ℕ) : Gx n fun x : E => x := by
  refine ⟨contDiff_id, 1, 1, zero_le_one, zero_le_one, fun k _ x => ?_⟩
  rw [one_mul, one_mul]
  have e1 : 1 ≤ exp ‖x‖ := one_le_exp (norm_nonneg x)
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]; linarith [add_one_le_exp ‖x‖]
  · rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun x : E => x) = fun _ => ContinuousLinearMap.id ℝ E := by funext z; exact (hasFDerivAt_id z).fderiv
    rw [e]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le.trans e1
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp only [Pi.zero_apply, norm_zero]; positivity

theorem Gx.sq (n : ℕ) : Gx n fun x : E => ‖x‖ ^ 2 := by
  have := Gx.bilin (innerSL ℝ) (Gx.id (E := E) n) (Gx.id n)
  refine (iff_of_eq (congrArg (Gx n) (funext fun x => ?_))).mp this
  exact real_inner_self_eq_norm_sq x

theorem Gx.mul {n : ℕ} {f g : E → ℝ} (hf : Gx n f) (hg : Gx n g) : Gx n fun x => f x * g x := Gx.bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem Gx.add {n : ℕ} {f g : E → W} (hf : Gx n f) (hg : Gx n g) : Gx n fun x => f x + g x := by
  obtain ⟨cf, A, B, A0, B0, H⟩ := hf
  obtain ⟨cg, A', B', A0', B0', H'⟩ := hg
  refine ⟨cf.add cg, A + A', B + B', by positivity, by positivity, fun k hk z => ?_⟩
  have e : iteratedFDeriv ℝ k (fun z => f z + g z) z = iteratedFDeriv ℝ k f z + iteratedFDeriv ℝ k g z :=
    iteratedFDeriv_add_apply (cf.contDiffAt.of_le (by exact_mod_cast hk)) (cg.contDiffAt.of_le (by exact_mod_cast hk))
  rw [e]
  have e1 : exp (B * ‖z‖) ≤ exp ((B + B') * ‖z‖) := exp_le_exp.mpr (by gcongr; linarith)
  have e2 : exp (B' * ‖z‖) ≤ exp ((B + B') * ‖z‖) := exp_le_exp.mpr (by gcongr; linarith)
  calc _ ≤ A * exp (B * ‖z‖) + A' * exp (B' * ‖z‖) := (norm_add_le _ _).trans (add_le_add (H k hk z) (H' k hk z))
    _ ≤ A * exp ((B + B') * ‖z‖) + A' * exp ((B + B') * ‖z‖) := by gcongr
    _ = _ := by ring

section target

variable [FiniteDimensional ℝ E] {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The identification of a linear form with a vector. -/
noncomputable def dualT (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : (E →L[ℝ] ℝ) →L[ℝ] E where
  toFun := fun T => (InnerProductSpace.toDual ℝ E).symm T
  map_add' := fun T T' => map_add _ T T'
  map_smul' := fun c T => by simp [map_smulₛₗ]
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

/-- The field of the flow of a target whose derivatives up to the order `n + 1` grow at most exponentially. -/
theorem score_of {n : ℕ} (hL : Gx (n + 1) L) : Gx n (scr L) := by
  have h := (hL.fder.clm (dualT E)).smul_const (-1)
  have e : (fun x => (-1:ℝ) • dualT E (fderiv ℝ L x)) = scr L := by
    funext x; rw [neg_smul, one_smul]; rfl
  rwa [e] at h

theorem field_of {n : ℕ} (hs : Gx n (scr L)) : Gx n (fld (scr L)) := hs.smul_const _

variable [MeasurableSpace E] [BorelSpace E]

/-- The score of a regular target has two derivatives with at most exponential growth. -/
theorem score_two (h : Tame L m b M Γ γ) : Gx 2 (scr L) := by
  have M0 := h.M0
  have G0 := h.G0
  have hs : ∀ x, HasFDerivAt (scr L) (-(Hess L x)) x := fun x => (h.hasD x).neg
  have e1 : fderiv ℝ (scr L) = fun x => -(Hess L x) := by funext x; exact (hs x).fderiv
  have c2 : ContDiff ℝ 2 (scr L) := h.contScr.of_le (by norm_num)
  have c1 : ContDiff ℝ 1 (fderiv ℝ (scr L)) := c2.fderiv_right (by norm_num)
  refine ⟨by exact_mod_cast c2, ‖scr L 0‖ + 2 * M + Γ, 1 + γ, by positivity, by have := h.g0; positivity, fun k hk x => ?_⟩
  have ex1 : 1 ≤ exp ((1 + γ) * ‖x‖) := one_le_exp (by have := h.g0; positivity)
  have x0 := norm_nonneg x
  have s0 := norm_nonneg (scr L 0)
  have x1 : ‖x‖ ≤ exp ((1 + γ) * ‖x‖) := by
    have a := add_one_le_exp ((1 + γ) * ‖x‖)
    have b : 0 ≤ γ * ‖x‖ := mul_nonneg h.g0 x0
    linarith
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    refine (h.growth x).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left x1 M0.le, mul_le_mul_of_nonneg_left ex1 s0, mul_nonneg M0.le (zero_le_one.trans ex1), mul_nonneg G0 (zero_le_one.trans ex1)]
  · rw [norm_iteratedFDeriv_one, e1, norm_neg]
    refine (h.hess x).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left ex1 M0.le, mul_nonneg s0 (zero_le_one.trans ex1), mul_nonneg G0 (zero_le_one.trans ex1), mul_nonneg M0.le (zero_le_one.trans ex1)]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    have b := ((c1.differentiable (by norm_num)) x).hasFDerivAt.le_of_lip' (C := Γ * exp (γ * ‖x‖)) (by positivity) (by
      filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [e1]
      have := h.third x y hy.le
      calc ‖-(Hess L y) - -(Hess L x)‖ = ‖Hess L y - Hess L x‖ := by rw [← norm_neg]; congr 1; abel
        _ ≤ _ := this)
    refine b.trans ?_
    have e2 : exp (γ * ‖x‖) ≤ exp ((1 + γ) * ‖x‖) := exp_le_exp.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left e2 G0, mul_nonneg s0 (zero_le_one.trans ex1), mul_nonneg M0.le (zero_le_one.trans ex1)]

end target

end RTS.GapGrow
