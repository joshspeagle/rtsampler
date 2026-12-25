import RTS.Bias.ShortTrajectories.ExponentialGrowth
import RTS.Bias.ShortTrajectories.ShortLengthsFromOne

/-!
# Expansions along short trajectories in the mean (paper: `thm:clean-general`)

* `Ex G`: `G` is continuous on the phase space and grows at most exponentially in the position. Such functions are square integrable.
* `rev_id`: `E [U(z_S) V(z_0)] = E [U(z_0) V(z_S)]` for functions that are even in the direction.
* `lie_parity`, `odd_zero`: derivatives of odd order along the flow are odd in the direction, and their means with even weights are zero.
* `wexp`: the expansion of `E [w(z_0) g(z_S)]` in the length `S`, uniformly over the even weights `w`, with a remainder in terms of the norm of `w`.
* `mean_gen`: the mean of the second derivative along the flow is the generator of the overdamped Langevin equation divided by `D`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.GapExp

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot GapGrow GapSmall ShadowWord
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- Continuous functions on the phase space that grow at most exponentially in the position. -/
def Ex (G : Phase E → ℝ) : Prop := Continuous G ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z, |G z| ≤ A * exp (B * ‖z.1‖)

/-- The same for functions of the position. -/
def Eg (g : E → ℝ) : Prop := Continuous g ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x, |g x| ≤ A * exp (B * ‖x‖)

/-- Functions that are even in the direction. -/
def Ev (G : Phase E → ℝ) : Prop := ∀ z, G (Sampler.flip z) = G z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Eg.fst {g : E → ℝ} (h : Eg g) : Ex fun z : Phase E => g z.1 := by
  obtain ⟨c, A, B, A0, B0, H⟩ := h
  exact ⟨c.comp continuous_fst, A, B, A0, B0, fun z => H z.1⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ex.mul {F G : Phase E → ℝ} (hF : Ex F) (hG : Ex G) : Ex fun z => F z * G z := by
  obtain ⟨c, A, B, A0, B0, H⟩ := hF
  obtain ⟨c', A', B', A0', B0', H'⟩ := hG
  refine ⟨c.mul c', A * A', B + B', by positivity, by positivity, fun z => ?_⟩
  rw [abs_mul]
  calc _ ≤ (A * exp (B * ‖z.1‖)) * (A' * exp (B' * ‖z.1‖)) := by gcongr; exacts [H z, H' z]
    _ = _ := by rw [add_mul, exp_add]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ex.add {F G : Phase E → ℝ} (hF : Ex F) (hG : Ex G) : Ex fun z => F z + G z := by
  obtain ⟨c, A, B, A0, B0, H⟩ := hF
  obtain ⟨c', A', B', A0', B0', H'⟩ := hG
  refine ⟨c.add c', A + A', B + B', by positivity, by positivity, fun z => ?_⟩
  have e1 : exp (B * ‖z.1‖) ≤ exp ((B + B') * ‖z.1‖) := exp_le_exp.mpr (by gcongr; linarith)
  have e2 : exp (B' * ‖z.1‖) ≤ exp ((B + B') * ‖z.1‖) := exp_le_exp.mpr (by gcongr; linarith)
  calc _ ≤ A * exp (B * ‖z.1‖) + A' * exp (B' * ‖z.1‖) := (abs_add_le _ _).trans (add_le_add (H z) (H' z))
    _ ≤ A * exp ((B + B') * ‖z.1‖) + A' * exp ((B + B') * ‖z.1‖) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ex.const_mul (c : ℝ) {F : Phase E → ℝ} (hF : Ex F) : Ex fun z => c * F z := by
  obtain ⟨k, A, B, A0, B0, H⟩ := hF
  refine ⟨k.const_mul c, |c| * A, B, by positivity, B0, fun z => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (H z) (abs_nonneg c)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ex.sub {F G : Phase E → ℝ} (hF : Ex F) (hG : Ex G) : Ex fun z => F z - G z := by
  have := hF.add (hG.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ex.sum {ι : Type*} (s : Finset ι) {F : ι → Phase E → ℝ} (hF : ∀ i ∈ s, Ex (F i)) : Ex fun z => ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, 0, 0, le_rfl, le_rfl, fun z => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (by simp)).add (ih fun j hj => hF j (by simp [hj]))

theorem Ex.comp_fl (h : Tame L m b M Γ γ) {F : Phase E → ℝ} (hF : Ex F) (S : ℝ) : Ex fun z => F (fl L S z) := by
  obtain ⟨k, A, B, A0, B0, H⟩ := hF
  refine ⟨k.comp (cont_fl h S), A * exp (B * |S|), B, by positivity, B0, fun z => (H _).trans ?_⟩
  rw [mul_assoc, ← exp_add]
  have := norm_flow_le (fld_lip h) S z
  gcongr
  calc B * ‖(fl L S z).1‖ ≤ B * (‖z.1‖ + |S|) := by gcongr; exact this
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ex_of {n : ℕ} {g : E × E → ℝ} (hg : Gr n g) : Ex fun z : Phase E => g (emb z) := by
  obtain ⟨A, B, A0, B0, H⟩ := hg.bound
  exact ⟨hg.1.continuous.comp isometry_emb.continuous, A, B, A0, B0, fun z => H (emb z) (by simp [emb])⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eg_of {n : ℕ} {g : E → ℝ} (hg : Gx n g) : Eg g := by
  obtain ⟨A, B, A0, B0, H⟩ := hg.bound
  exact ⟨hg.1.continuous, A, B, A0, B0, H⟩

variable [Nontrivial E]

theorem ex_phi (h : Tame L m b M Γ γ) (l : List Sub) : Ex (ph L l) := by
  obtain ⟨A, A0, H⟩ := phi_growth h l
  exact ⟨phi_cont h l, A, 2, A0, by norm_num, H⟩

theorem Ex.mem (h : Tame L m b M Γ γ) {F : Phase E → ℝ} (hF : Ex F) : MemLp F 2 (rho L) := by
  obtain ⟨k, A, B, A0, B0, H⟩ := hF
  rw [memLp_two_iff_integrable_sq k.aestronglyMeasurable]
  have i : Integrable (fun z : Phase E => A ^ 2 * exp (2 * B * ‖z.1‖)) (rho L) :=
    ((mp_pos (L := L)).integrable_comp (g := fun x : E => exp (2 * B * ‖x‖)) (by fun_prop)).mpr (h.expint (2 * B)) |>.const_mul _
  refine i.mono' (k.pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc _ ≤ (A * exp (B * ‖z.1‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (H z) 2
    _ = _ := by rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring

theorem prob_rho (h : Tame L m b M Γ γ) : IsProbabilityMeasure (rho L) := by
  haveI := h.prob
  rw [show rho L = (pos L).prod (unif E) from rfl]; infer_instance

theorem Ex.int (h : Tame L m b M Γ γ) {F : Phase E → ℝ} (hF : Ex F) : Integrable F (rho L) := by
  haveI := prob_rho h
  exact (hF.mem h).integrable (by norm_num)

theorem Eg.mem (h : Tame L m b M Γ γ) {g : E → ℝ} (hg : Eg g) : MemLp g 2 (pos L) := by
  obtain ⟨k, A, B, A0, B0, H⟩ := hg
  rw [memLp_two_iff_integrable_sq k.aestronglyMeasurable]
  refine ((h.expint (2 * B)).const_mul (A ^ 2)).mono' (k.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc _ ≤ (A * exp (B * ‖x‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (H x) 2
    _ = _ := by rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring

theorem mp_flip (h : Tame L m b M Γ γ) : MeasurePreserving (Sampler.flip : Phase E → Phase E) (rho L) (rho L) :=
  flip_rho

/-- **Reversal.** `E [U(z_S) V(z_0)] = E [U(z_0) V(z_S)]` for functions that are even in the direction. -/
theorem rev_id (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) {U V : Phase E → ℝ} (hU : Ex U) (hV : Ex V) (eU : Ev U) (eV : Ev V) :
    ∫ z, U (fl L S z) * V z ∂rho L = ∫ z, U z * V (fl L S z) ∂rho L := by
  have mp := (mp_flip h).comp (mp_fl h hD S)
  have m : AEStronglyMeasurable (fun z => U (fl L S z) * V z) (rho L) := ((hU.comp_fl h S).mul hV).1.aestronglyMeasurable
  have e := ReversibleChain.integral_mp mp (g := fun z => U (fl L S z) * V z) m
  rw [← e]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have f : fl L S (Sampler.flip (fl L S z)) = Sampler.flip z := flow_flip_flow (fld_lip h) S z
  simp only [Function.comp_apply, f, eU z, eV (fl L S z)]

/-- Means with a weight that is even and a function that is odd in the direction are zero. -/
theorem odd_zero (h : Tame L m b M Γ γ) {F : Phase E → ℝ} (cF : Continuous F) (hF : ∀ z, F (Sampler.flip z) = -F z) : ∫ z, F z ∂rho L = 0 := by
  have e := ReversibleChain.integral_mp (mp_flip h) (g := F) cF.aestronglyMeasurable
  simp only [hF, integral_neg] at e
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Derivatives of odd order along the flow are odd in the direction, for a function that is even in the direction. -/
theorem lie_parity {n : ℕ} {F : E → E} (hF : ContDiff ℝ n F) {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) (eg : ∀ p : E × E, g (p.1, -p.2) = g p) :
    ∀ k ≤ n + 1, ∀ p : E × E, lieN F g k (p.1, -p.2) = (-1) ^ k * lieN F g k p
  | 0, _ => fun p => by rw [pow_zero, one_mul]; exact eg p
  | k + 1, hk => fun p => by
    have ih := lie_parity hF hg eg k (by omega)
    have d : Differentiable ℝ (lieN F g k) := (TextCleanMisc.contDiff_lieN hF hg k (by omega)).differentiable (by
      have : n + 1 - k ≠ 0 := by omega
      exact_mod_cast this)
    let R : E × E →L[ℝ] E × E := (ContinuousLinearMap.fst ℝ E E).prod (-(ContinuousLinearMap.snd ℝ E E))
    have eR : ∀ p : E × E, R p = (p.1, -p.2) := fun p => rfl
    have e1 : HasFDerivAt (fun p => lieN F g k (R p)) ((fderiv ℝ (lieN F g k) (R p)).comp R) p := (d (R p)).hasFDerivAt.comp p R.hasFDerivAt
    have e2 : HasFDerivAt (fun p => lieN F g k (R p)) (((-1 : ℝ) ^ k) • fderiv ℝ (lieN F g k) p) p := by
      have : (fun p => lieN F g k (R p)) = fun p => ((-1 : ℝ) ^ k) • lieN F g k p := by funext q; rw [eR, ih q, smul_eq_mul]
      rw [this]; exact (d p).hasFDerivAt.const_smul ((-1 : ℝ) ^ k)
    have u : fderiv ℝ (lieN F g k) (R p) (R (field F p)) = (-1) ^ k * fderiv ℝ (lieN F g k) p (field F p) :=
      congrArg (fun T : E × E →L[ℝ] ℝ => T (field F p)) (e1.unique e2)
    change fderiv ℝ (lieN F g k) (p.1, -p.2) (field F (p.1, -p.2)) = (-1) ^ (k + 1) * fderiv ℝ (lieN F g k) p (field F p)
    have f : field F (p.1, -p.2) = -(R (field F p)) := by
      rw [eR]; unfold field; ext <;> simp [tang_neg]
    rw [f, map_neg, ← eR, u]; ring

/-- The expansion of a function along a short trajectory. -/
theorem expand (h : Tame L m b M Γ γ) {n : ℕ} (hn : n ≤ 5) {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) (hb : Gr 0 (lieN (fld (scr L)) g (n + 1))) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ S : ℝ, 0 ≤ S → S ≤ 1 → ∀ z : Phase E,
      |g (emb (fl L S z)) - ∑ i ∈ Finset.range (n + 1), lieN (fld (scr L)) g i (emb z) / i.factorial * S ^ i| ≤ A * exp (B * ‖z.1‖) * S ^ (n + 1) := by
  obtain ⟨A, B, A0, B0, H⟩ := hb.bound
  have hF : ContDiff ℝ n (fld (scr L)) := (h.contScr.const_smul _).of_le (by exact_mod_cast hn)
  refine ⟨A * exp B, B, by positivity, B0, fun S S0 S1 z => ?_⟩
  have c := TextCleanMisc.chain (n + 1) (fun i t => lieN (fld (scr L)) g i (emb (fl L t z))) (M := A * exp B * exp (B * ‖z.1‖)) (t := S) (by positivity)
    (fun i hi t => TextCleanMisc.lie_deriv (fld_lip h) hF hg hi z t) (fun t ht => by
      refine (H _ (by simp [emb])).trans ?_
      have q := norm_flow_le (fld_lip h) t z
      rw [mul_assoc, ← exp_add]
      rw [abs_of_nonneg S0] at ht
      have q' : ‖(emb (fl L t z)).1‖ ≤ ‖z.1‖ + 1 := q.trans (by linarith)
      gcongr
      calc B * ‖(emb (fl L t z)).1‖ ≤ B * (‖z.1‖ + 1) := by gcongr
        _ = _ := by ring)
  have z0 : fl L 0 z = z := fl_zero h z
  simp only [z0, abs_of_nonneg S0] at c
  exact c

/-- **The expansion of `E [w(z_0) g(z_S)]`**, uniformly over the weights. -/
theorem wexp (h : Tame L m b M Γ γ) {n : ℕ} (hn : n ≤ 5) {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g)
    (hk : ∀ k ≤ n + 1, Gr 0 (lieN (fld (scr L)) g k)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 ≤ S → S ≤ 1 → ∀ w : Phase E → ℝ, Ex w →
      |∫ z, w z * g (emb (fl L S z)) ∂rho L - ∑ i ∈ Finset.range (n + 1), (∫ z, w z * lieN (fld (scr L)) g i (emb z) ∂rho L) / i.factorial * S ^ i| ≤
        C * S ^ (n + 1) * √(∫ z, w z ^ 2 ∂rho L) := by
  obtain ⟨A, B, A0, B0, H⟩ := expand h hn hg (hk (n + 1) le_rfl)
  have eE : Ex fun z : Phase E => A * exp (B * ‖z.1‖) := ⟨by fun_prop, A, B, A0, B0, fun z => by rw [abs_of_nonneg (by positivity)]⟩
  refine ⟨√(∫ z : Phase E, (A * exp (B * ‖z.1‖)) ^ 2 ∂rho L), sqrt_nonneg _, fun S S0 S1 w hw => ?_⟩
  have eg : Ex fun z : Phase E => g (emb (fl L S z)) := (ex_of (hk 0 (Nat.zero_le _))).comp_fl h S
  have ei : ∀ i ∈ Finset.range (n + 1), Ex fun z : Phase E => lieN (fld (scr L)) g i (emb z) / i.factorial * S ^ i := fun i hi => by
    have := (ex_of (hk i (Finset.mem_range.mp hi).le)).const_mul (((i.factorial : ℝ))⁻¹ * S ^ i)
    refine (iff_of_eq (congrArg Ex (funext fun z => ?_))).mp this
    ring
  have es := Ex.sum (Finset.range (n + 1)) ei
  have s1 : ∫ z, w z * ∑ i ∈ Finset.range (n + 1), lieN (fld (scr L)) g i (emb z) / i.factorial * S ^ i ∂rho L =
      ∑ i ∈ Finset.range (n + 1), (∫ z, w z * lieN (fld (scr L)) g i (emb z) ∂rho L) / i.factorial * S ^ i := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i hi => (hw.mul (ei i hi)).int h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ z : Phase E, w z * (lieN (fld (scr L)) g i (emb z) / i.factorial * S ^ i) = w z * lieN (fld (scr L)) g i (emb z) * ((i.factorial : ℝ)⁻¹ * S ^ i) := fun z => by ring
    simp only [this]
    rw [integral_mul_const]; ring
  rw [← s1, ← integral_sub ((hw.mul eg).int h) ((hw.mul es).int h)]
  have e2 : ∀ z, w z * g (emb (fl L S z)) - w z * ∑ i ∈ Finset.range (n + 1), lieN (fld (scr L)) g i (emb z) / i.factorial * S ^ i =
      w z * (g (emb (fl L S z)) - ∑ i ∈ Finset.range (n + 1), lieN (fld (scr L)) g i (emb z) / i.factorial * S ^ i) := fun z => by ring
  simp only [e2]
  have eR := eg.sub es
  refine (cs (hw.mem h) (eR.mem h)).2.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  have Sn : 0 ≤ S ^ (n + 1) := by positivity
  calc _ ≤ √(∫ z : Phase E, (S ^ (n + 1)) ^ 2 * (A * exp (B * ‖z.1‖)) ^ 2 ∂rho L) := by
        refine sqrt_le_sqrt (integral_mono (eR.mem h).integrable_sq ((eE.mem h).integrable_sq.const_mul _) fun z => ?_)
        have := pow_le_pow_left₀ (abs_nonneg _) (H S S0 S1 z) 2
        rw [sq_abs] at this
        refine this.trans (le_of_eq (by ring))
    _ = _ := by rw [integral_const_mul, sqrt_mul (by positivity), sqrt_sq Sn]; ring

/-- The generator of the overdamped Langevin equation. -/
noncomputable def gen (L ψ : E → ℝ) (x : E) : ℝ := Δ ψ x + ⟪scr L x, gradient ψ x⟫

/-- The mean over the direction of the second derivative along the flow. -/
theorem mean_gen (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {ψ : E → ℝ} (cψ : ContDiff ℝ 3 ψ) {a : E → ℝ} (ha : Eg a)
    (h2 : Gr 0 (lieN (fld (scr L)) (fun p => ψ p.1) 2)) :
    ∫ z : Phase E, a z.1 * lieN (fld (scr L)) (fun p => ψ p.1) 2 (emb z) ∂rho L = (∫ x, a x * gen L ψ x ∂pos L) / Module.finrank ℝ E := by
  have e := int_split h ((ha.fst.mul (ex_of h2)).int h)
  rw [e, ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have g : ∫ u : Dir E, lieN (fld (scr L)) (fun p => ψ p.1) 2 (emb (x, u)) ∂unif E = gen L ψ x / Module.finrank ℝ E := TextCleanMisc.generator (L := L) cψ hD x
  change ∫ u : Dir E, a x * lieN (fld (scr L)) (fun p => ψ p.1) 2 (emb (x, u)) ∂unif E = _
  rw [integral_const_mul, g]; ring

end RTS.GapExp
