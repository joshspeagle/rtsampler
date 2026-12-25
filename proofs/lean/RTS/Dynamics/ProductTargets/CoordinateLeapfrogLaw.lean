import RTS.Dynamics.ProductTargets.CoordinateEnergyFunctions

/-!
# The stationary law of one coordinate under the leapfrog map (paper: `thm:product`)

`mu`: the law `Z⁻¹ e^{-L} ⊗ N(0,1)` of a coordinate. The leapfrog map preserves Lebesgue measure and changes the energy by
`η³ ths` per step, so averages of functions of polynomial growth move by `O(η²)` over a bounded time.
-/

open Real MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace RTS.PairLaw

open ScoreMoments LeapMap LeapFun StepFun

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- The law of a coordinate and its velocity. -/
noncomputable def mu (L : ℝ → ℝ) : Measure Z := ((volume : Measure ℝ).tilted fun x => -L x).prod (gaussianReal 0 1)

/-- The energy of a coordinate. -/
noncomputable def En (L : ℝ → ℝ) (z : Z) : ℝ := L z.1 + z.2 ^ 2 / 2

/-- The normalizing constant. -/
noncomputable def nc (L : ℝ → ℝ) : ℝ := (∫ x, exp (-L x)) * √(2 * π)

theorem prob (P : Pot L s s1 s2 s3 M) : IsProbabilityMeasure (mu L) := by
  have : NeZero (volume : Measure ℝ) := inferInstance
  have := isProbabilityMeasure_tilted P.int
  unfold mu; infer_instance

theorem nc_pos (P : Pot L s s1 s2 s3 M) : 0 < nc L := by
  have : 0 < ∫ x, exp (-L x) := integral_exp_pos P.int
  unfold nc; positivity

theorem mu_eq (P : Pot L s s1 s2 s3 M) :
    mu L = (volume : Measure Z).withDensity fun z => ENNReal.ofReal ((nc L)⁻¹ * exp (-En L z)) := by
  have cL := P.cL
  have p : 0 < ∫ x, exp (-L x) := integral_exp_pos P.int
  rw [mu, Measure.tilted, gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity (by fun_prop) (by fun_prop),
    ← volume_eq_prod]
  congr 1
  funext z
  rw [gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [gaussianPDFReal, En, nc, NNReal.coe_one, sub_zero, mul_one]
  rw [neg_add, exp_add, mul_inv]
  ring_nf

theorem mu_int (P : Pot L s s1 s2 s3 M) (f : Z → ℝ) : ∫ z, f z ∂mu L = (nc L)⁻¹ * ∫ z, f z * exp (-En L z) := by
  have cL := P.cL
  have p := nc_pos P
  rw [mu_eq P, integral_withDensity_eq_integral_toReal_smul (by unfold En; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

theorem mu_integrable (P : Pot L s s1 s2 s3 M) (f : Z → ℝ) :
    Integrable f (mu L) ↔ Integrable fun z => f z * exp (-En L z) := by
  have cL := P.cL
  have p := nc_pos P
  rw [mu_eq P, integrable_withDensity_iff_integrable_smul' (by unfold En; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal ((nc L)⁻¹ * exp (-En L z))).toReal • f z) = fun z => (nc L)⁻¹ * (f z * exp (-En L z)) := by
    funext z
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  rw [e, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero p.ne'))]

theorem gauss_pow (k : ℕ) : Integrable (fun v : ℝ => (1 + |v|) ^ k) (gaussianReal 0 1) := by
  have h : MemLp (fun v : ℝ => 1 + |v|) k (gaussianReal 0 1) := by
    refine (memLp_const 1).add ?_
    exact (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)).norm
  refine (integrable_norm_iff (by fun_prop)).mp (h.integrable_norm_pow'.congr (.of_forall fun x => ?_))
  simp

/-- All powers of the growth function are integrable. -/
theorem w_int (P : Pot L s s1 s2 s3 M) (k : ℕ) : Integrable (fun z => w s z ^ k) (mu L) := by
  have cs := P.cs
  have a : Integrable (fun x => (1 + |s x|) ^ k) ((volume : Measure ℝ).tilted fun x => -L x) := by
    rw [integrable_tilted_iff P.int]
    refine (P.pow_int k).congr (.of_forall fun x => ?_)
    simp only [smul_eq_mul]; ring
  refine (a.mul_prod (gauss_pow k)).mono' (by unfold w; fun_prop) (.of_forall fun z => ?_)
  have := w0 s z
  rw [norm_eq_abs, abs_of_pos (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ this.le ?_ k
  unfold w
  nlinarith [mul_nonneg (abs_nonneg z.2) (abs_nonneg (s z.1))]

theorem w_lint (P : Pot L s s1 s2 s3 M) (k : ℕ) : Integrable fun z => w s z ^ k * exp (-En L z) :=
  (mu_integrable P _).mp (w_int P k)

/-! ### Measure and reversal -/

theorem cont_S (P : Pot L s s1 s2 s3 M) (η : ℝ) : Continuous (S s η) := by
  have := P.cs
  unfold S nv mid; fun_prop

theorem preserving (P : Pot L s s1 s2 s3 M) (η : ℝ) : MeasurePreserving (S s η) (volume : Measure Z) volume := by
  have cs := P.cs
  -- a drift
  have dr : MeasurePreserving (fun z : Z => (z.1 + η / 2 * z.2, z.2)) (volume : Measure Z) volume := by
    have h : MeasurePreserving (fun z : ℝ × ℝ => (z.1, η / 2 * z.1 + z.2)) (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun v x => η / 2 * v + x) (by fun_prop)
        (.of_forall fun v => map_add_left_eq_self volume _)
    have := (measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
      (h.comp (measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
    have e : (fun z : Z => (z.1 + η / 2 * z.2, z.2)) =
        Prod.swap ∘ (fun z : ℝ × ℝ => (z.1, η / 2 * z.1 + z.2)) ∘ Prod.swap := by
      funext z; simp [add_comm]
    rw [e]; exact this
  have ki : MeasurePreserving (fun z : Z => (z.1, z.2 + η * s z.1)) (volume : Measure Z) volume :=
    (MeasurePreserving.id volume).skew_product (g := fun x v => v + η * s x) (by fun_prop)
      (.of_forall fun x => map_add_right_eq_self volume _)
  exact dr.comp (ki.comp dr)

/-- Reversal of the velocity. -/
def Rv (z : Z) : Z := (z.1, -z.2)

theorem w_Rv (z : Z) : w s (Rv z) = w s z := by simp [w, Rv]

theorem S_Rv (s : ℝ → ℝ) (η : ℝ) (z : Z) : S s η (Rv (S s η z)) = Rv z := by
  have e : mid η (Rv (S s η z)) = mid η z := by simp only [mid, Rv, S]; ring
  simp only [S, nv]
  rw [show mid η (Rv (mid η z + η / 2 * (z.2 + η * s (mid η z)), z.2 + η * s (mid η z))) = mid η z from e]
  simp only [Rv, mid]
  ext <;> simp <;> ring

theorem iter_Rv (s : ℝ → ℝ) (η : ℝ) (n : ℕ) (z : Z) : (S s η)^[n] (Rv ((S s η)^[n] z)) = Rv z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, S_Rv]

theorem energy_step (P : Pot L s s1 s2 s3 M) (η : ℝ) (z : Z) :
    En L (S s η z) - En L z = η ^ 3 * ths s s1 s2 η z := by
  rw [← energy_leap P η z]
  simp only [En, S, nv]; ring

theorem energy_iter (P : Pot L s s1 s2 s3 M) (η : ℝ) (n : ℕ) (z : Z) :
    En L ((S s η)^[n] z) - En L z = ∑ j ∈ Finset.range n, η ^ 3 * ths s s1 s2 η ((S s η)^[j] z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, ← energy_step P, Function.iterate_succ_apply']; ring

theorem cont_En (P : Pot L s s1 s2 s3 M) : Continuous (En L) := by have := P.cL; unfold En; fun_prop

theorem exp_diff (a b : ℝ) : |exp (-a) - exp (-b)| ≤ |b - a| * (exp (-a) + exp (-b)) := by
  have h : ∀ a b : ℝ, a ≤ b → |exp (-a) - exp (-b)| ≤ |b - a| * exp (-a) := fun a b h => by
    rw [abs_of_nonneg (by linarith [exp_le_exp.mpr (by linarith : -b ≤ -a)]), abs_of_nonneg (by linarith)]
    have := add_one_le_exp (-(b - a))
    have e : exp (-b) = exp (-a) * exp (-(b - a)) := by rw [← exp_add]; ring_nf
    rw [e]
    nlinarith [exp_pos (-a)]
  rcases le_total a b with c | c
  · exact (h a b c).trans (by gcongr; linarith [exp_pos (-b)])
  · rw [abs_sub_comm, abs_sub_comm b a]; exact (h b a c).trans (by gcongr; linarith [exp_pos (-a)])

/-- **Averages along the leapfrog map.** -/
theorem drift (P : Pot L s s1 s2 s3 M) (Θ : ℝ) (p : ℕ) : ∃ K, 0 ≤ K ∧ ∀ (η : Eta) (n : ℕ), n * η.1 ≤ Θ →
    ∀ (f : Z → ℝ) (C : ℝ), Measurable f → (∀ z, |f z| ≤ C * w s z ^ p) →
      Integrable (fun z => f ((S s η.1)^[n] z)) (mu L) ∧
      |∫ z, f ((S s η.1)^[n] z) ∂mu L - ∫ z, f z ∂mu L| ≤ K * C * η.1 ^ 2 := by
  obtain ⟨E, E1, hE⟩ := iter_unif P Θ
  obtain ⟨q, D, hq⟩ := ub_ths P
  have cE := cont_En P
  have ncp := nc_pos P
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z, w s z ^ (p + q) * exp (-En L z) := ⟨_, rfl⟩
  have I0 : 0 ≤ I := hI ▸ integral_nonneg fun z => by have := w0 s z; positivity
  have D0 : 0 ≤ D := (hq ⟨1, zero_le_one, le_rfl⟩).nonneg
  refine ⟨(nc L)⁻¹ * (E ^ p * (|Θ| * (D * E ^ q)) * (1 + E ^ (p + q)) * I), by positivity, fun η n hn f C mf hf => ?_⟩
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (pow_pos (w0 s 0) p)
  obtain ⟨T, hT⟩ : ∃ T, T = (S s η.1)^[n] := ⟨_, rfl⟩
  have cT : Continuous T := hT ▸ (cont_S P η.1).iterate n
  have pT : MeasurePreserving T (volume : Measure Z) volume := hT ▸ (preserving P η.1).iterate n
  have wT : ∀ z, w s (T z) ≤ E * w s z := hT ▸ (hE η.1 n η.2.1 η.2.2 hn).2
  have wT' : ∀ z, w s z ≤ E * w s (T z) := fun z => by
    have := wT (Rv (T z))
    rw [hT, iter_Rv, w_Rv, w_Rv] at this
    rwa [hT]
  have fT : ∀ z, |f (T z)| ≤ C * (E ^ p * w s z ^ p) := fun z => (hf _).trans (by
    rw [← mul_pow]; have := (w0 s (T z)).le; gcongr; exact wT z)
  have mfT : Measurable fun z => f (T z) := mf.comp cT.measurable
  have cw : Continuous (w s) := by have := P.cs; unfold w; fun_prop
  -- the energy change
  have dE : ∀ z, |En L (T z) - En L z| ≤ |Θ| * (D * E ^ q) * η.1 ^ 2 * w s z ^ q := fun z => by
    have w1 := (w0 s z).le
    have e0 := η.2.1
    rw [hT, energy_iter P]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j ∈ Finset.range n, η.1 ^ 3 * (D * (E * w s z) ^ q) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have jn : (j : ℝ) * η.1 ≤ Θ := le_trans (by
            have : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
            gcongr) hn
          have := (w0 s ((S s η.1)^[j] z)).le
          gcongr
          refine ((hq η).b0 _).trans ?_
          gcongr
          exact (hE η.1 j e0 η.2.2 jn).2 z
      _ = (n * η.1) * (D * E ^ q) * η.1 ^ 2 * w s z ^ q := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]; ring
      _ ≤ _ := by gcongr; exact hn.trans (le_abs_self _)
  have if1 : Integrable fun z => f (T z) * exp (-En L z) := by
    refine ((w_lint P p).const_mul (C * E ^ p)).mono' (mfT.mul (by fun_prop : Measurable fun z => exp (-En L z))).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), ← mul_assoc, mul_assoc C]
    gcongr; exact fT z
  have if0 : Integrable fun z => f z * exp (-En L z) := by
    refine ((w_lint P p).const_mul C).mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), ← mul_assoc]
    gcongr; exact hf z
  have emb : ∫ z, f (T z) * exp (-En L (T z)) = ∫ z, f z * exp (-En L z) := by
    have := integral_map (μ := (volume : Measure Z)) cT.aemeasurable (f := fun z => f z * exp (-En L z)) (by fun_prop)
    rw [pT.map_eq] at this
    exact this.symm
  have if2 : Integrable fun z => f (T z) * exp (-En L (T z)) := (pT.integrable_comp (by fun_prop)).mpr if0
  have iw : Integrable fun z => w s (T z) ^ (p + q) * exp (-En L (T z)) :=
    (pT.integrable_comp (by fun_prop)).mpr (w_lint P (p + q))
  have ew : ∫ z, w s (T z) ^ (p + q) * exp (-En L (T z)) = I := by
    have := integral_map (μ := (volume : Measure Z)) cT.aemeasurable
      (f := fun z => w s z ^ (p + q) * exp (-En L z)) (by fun_prop)
    rw [pT.map_eq] at this
    rw [hI]; exact this.symm
  rw [← hT]
  refine ⟨(mu_integrable P _).mpr if1, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = C * E ^ p * (|Θ| * (D * E ^ q) * η.1 ^ 2) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have pt : ∀ z, |f (T z) * exp (-En L z) - f (T z) * exp (-En L (T z))| ≤
      A * (w s z ^ (p + q) * exp (-En L z)) + A * E ^ (p + q) * (w s (T z) ^ (p + q) * exp (-En L (T z))) := fun z => by
    have w1 := (w0 s z).le
    have w2 := (w0 s (T z)).le
    have h1 : w s z ^ (p + q) ≤ E ^ (p + q) * w s (T z) ^ (p + q) := by rw [← mul_pow]; gcongr; exact wT' z
    rw [← mul_sub, abs_mul]
    calc _ ≤ (C * (E ^ p * w s z ^ p)) * ((|Θ| * (D * E ^ q) * η.1 ^ 2 * w s z ^ q) * (exp (-En L z) + exp (-En L (T z)))) := by
          gcongr
          exacts [fT z, (exp_diff _ _).trans (by gcongr; exact dE z)]
      _ = A * (w s z ^ (p + q) * exp (-En L z)) + A * (w s z ^ (p + q) * exp (-En L (T z))) := by rw [hA]; ring
      _ ≤ A * (w s z ^ (p + q) * exp (-En L z)) + A * ((E ^ (p + q) * w s (T z) ^ (p + q)) * exp (-En L (T z))) := by gcongr
      _ = _ := by ring
  rw [mu_int P, mu_int P, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ncp), ← emb, ← integral_sub if1 if2]
  have i1 := (w_lint P (p + q)).const_mul A
  have i2 := iw.const_mul (A * E ^ (p + q))
  have := (abs_integral_le_integral_abs).trans (integral_mono (if1.sub if2).abs (i1.add i2) pt)
  have k : ∫ z, (A * (w s z ^ (p + q) * exp (-En L z)) + A * E ^ (p + q) * (w s (T z) ^ (p + q) * exp (-En L (T z)))) =
      A * I + A * E ^ (p + q) * I := by
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, ew, ← hI]
  calc _ ≤ (nc L)⁻¹ * (A * I + A * E ^ (p + q) * I) := by gcongr; exact this.trans k.le
    _ = _ := by rw [hA]; ring

end RTS.PairLaw
