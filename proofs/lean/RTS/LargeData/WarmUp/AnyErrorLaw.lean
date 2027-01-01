import RTS.Directional.StepRule.AnyErrorChain
import RTS.LargeData.GaussianRates.GaussianStationaryLaw

/-!
# The stationary law of the algorithm when the errors have any law (paper: `thm:rule`, `thm:automatic`)

Two copies of the chain with the same random numbers differ by a vector that changes linearly in every step. The mean square of this
difference decays geometrically if the damping compensates its own fluctuations (`Ps_decay`). Then a squared distance contracts in mean in
every step (`GsrWeight.weight_of_decay`), and `GsrLaw.one_law` gives exactly one stationary law with finite second moments
(`HalfLaw.stationary`). The squared distance is a combination of squares of linear functions, so its mean after one step is the one for
finitely many halves (`HalfLaw.sub_sum`).
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.NoiseLimit RTS.DampCov RTS.DampLimit
open RTS.GsrWeight (Qd Ph Ps Ph_succ)
open scoped RealInnerProductSpace

namespace RTS.AnyError

section decay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {h c s q : ℝ}

/-- The mean square of the difference of two copies decays geometrically whenever the damping compensates its own fluctuations. -/
theorem Ps_decay (S : Step p K A H J V h c s q) (s0 : 0 < s) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) :
    ∃ C r, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ k d, Ps p K H h c k d ≤ C * (1 - r) ^ k * Ps p K H h c 0 d := by
  obtain ⟨κ, κ0, κ1, two⟩ := two_steps S s0 hχ
  let f : E × E → ℝ := fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  obtain ⟨M, M0, hM⟩ := quad_bound S (F := f) (by fun_prop) fun t z => by
    simp only [f, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
  obtain ⟨G, G0, dec⟩ := decay S hχ (κ := κ ^ 4) (δ := κ) (R := 0) (D := M) two κ0 le_rfl M0 κ1.le
    (.inl (pow_lt_pow_right_of_lt_one₀ κ0 κ1 (by norm_num))) (F := fun k => (Op p K H h c)^[k] f) (fun z => (le_abs_self _).trans (hM z))
    fun k z => by rw [Function.iterate_succ_apply']; simp
  have le : ∀ k d z, Ph p K H h c k d z ≤ f d * (Op p K H h c)^[k] f z := fun k d => by
    induction k with
    | zero =>
      intro z
      have a := abs_real_inner_le_norm z.1 d.1
      have b := abs_real_inner_le_norm z.2 d.2
      have t : |lin 0 z d| ≤ ‖z.1‖ * ‖d.1‖ + ‖z.2‖ * ‖d.2‖ := by
        simp only [lin, sub_zero]; exact (abs_add_le _ _).trans (add_le_add a b)
      calc lin 0 z d ^ 2 = |lin 0 z d| ^ 2 := (sq_abs _).symm
        _ ≤ (‖z.1‖ * ‖d.1‖ + ‖z.2‖ * ‖d.2‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) t 2
        _ ≤ (‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by nlinarith [sq_nonneg (‖z.1‖ * ‖d.2‖ - ‖z.2‖ * ‖d.1‖)]
    | succ k ih =>
      intro z
      rw [Ph_succ, Function.iterate_succ_apply', ← Op_mul]
      exact S.Op_mono ih z
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ i, Gs J V (stdOrthonormalBasis ℝ E i, 0) + ∑ i, Gs J V (0, stdOrthonormalBasis ℝ E i) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact add_nonneg (sum_nonneg fun i _ => S.Gs_nonneg _) (sum_nonneg fun i _ => S.Gs_nonneg _)
  refine ⟨G * N, 1 - κ, by positivity, by linarith, by linarith, fun k d => ?_⟩
  have one : ∀ z, Ph p K H h c k d z ≤ f d * (G * κ ^ k) * Gs J V z := fun z =>
    (le k d z).trans ((mul_le_mul_of_nonneg_left (dec k z) (by positivity)).trans (le_of_eq (by ring)))
  rw [GsrWeight.Ps_zero, sub_sub_cancel]
  calc Ps p K H h c k d ≤ f d * (G * κ ^ k) * N := by
        rw [Ps, hN, mul_add, mul_sum, mul_sum]; simp only [one_mul]
        exact add_le_add (sum_le_sum fun i _ => one _) (sum_le_sum fun i _ => one _)
    _ = _ := by simp only [f]; ring

end decay

namespace HalfLaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h c s : ℝ}
variable (T : HalfLaw P R v h)
include T

omit T [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
/-- The damping matrix is symmetric. -/
theorem Kd_sym (a b : Ω) (x y : E) : ⟪Kd (cutm (3 / 2) (R a)) (cutm (3 / 2) (R b)) x, y⟫ =
    ⟪x, Kd (cutm (3 / 2) (R a)) (cutm (3 / 2) (R b)) y⟫ := by
  have sy : ∀ (B : E →L[ℝ] E) x y, ⟪cutm (3 / 2) B x, y⟫ = ⟪x, cutm (3 / 2) B y⟫ := fun B => CutRule.diag_sym _ _
  simp only [Kd_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sy]
  ring

omit T in
/-- The difference of two copies after a step with the same draws. -/
theorem move_sub (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (b : Ω × Ω) (z z' : E × E) (ξ : E) (y : E × E) :
    lin 0 y (move R v H m h c s b (z, ξ) - move R v H m h c s b (z', ξ)) =
      lin 0 (DampCov.T H h c (Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2))) y) (z - z') := by
  have e : ∀ a a' : E × E, lin 0 y (a - a') = lin m y a - lin m y a' := fun a a' => by
    simp only [lin, Prod.fst_sub, Prod.snd_sub, sub_zero, inner_sub_right]; ring
  rw [e, lin_move sH, lin_move sH]
  simp only [lin, DampCov.T, Prod.fst_sub, Prod.snd_sub, sub_zero, inner_sub_right, inner_sub_left, inner_add_left, real_inner_smul_left,
      ← Kd_sym]
  ring

/-- A linear function of the new state has finite second moments under the law of the halves. -/
theorem fixed_memLp (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (z : E × E) (w : (E × E) × E) :
    MemLp (fun b => lin m z (move R v H m h c s b w)) 2 (P.prod P) := by
  have := T.prob
  have mK : Measurable fun b : Ω × Ω => ⟪ee h c z, Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)) w.1.2⟫ :=
    measurable_const.inner (T.kick_measurable measurable_fst measurable_snd measurable_const)
  have n : MemLp (fun b : Ω × Ω => h * ⟪ee h c z, (1 / 2 : ℝ) • (v b.1 + v b.2)⟫) 2 (P.prod P) :=
    ((((T.lv.comp_fst P).add (T.lv.comp_snd P)).const_smul (1 / 2 : ℝ)).const_inner (ee h c z)).const_mul h
  obtain ⟨t, ht⟩ : ∃ t, t = lin m (z.1 - h • H (ee h c z), (h / 2) • (z.1 - h • H (ee h c z))) w.1 + ⟪s • z.2, w.2⟫ := ⟨_, rfl⟩
  have k : MemLp (fun b : Ω × Ω => ⟪ee h c z, Kd (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)) w.1.2⟫) 2 (P.prod P) :=
    MemLp.of_bound mK.aestronglyMeasurable (‖ee h c z‖ * (3 * ‖w.1.2‖)) (.of_forall fun b => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((Kd _ _).le_of_opNorm_le (Kd_norm (T.cap _) (T.cap _)) _) (norm_nonneg _)))
  refine ((memLp_const t).add (k.add n)).ae_eq (.of_forall fun b => ?_)
  beta_reduce; rw [lin_move sH, ← ht]; rfl

/-- The mean of a sum of squares of linear functions of the difference of two copies. -/
theorem sub_sum (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω}
    (hQ : ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P)
    {W : E × E → ℝ} (hW : W ∈ Submodule.span ℝ (Set.range fun z D : E × E => lin 0 z D ^ 2)) (w w' : (E × E) × E) :
    Integrable (fun b => W (move R v H m h c s b w - move R v H m h c s b w')) (P.prod P) ∧
      ∫ b, W (move R v H m h c s b w - move R v H m h c s b w') ∂P.prod P =
        ∑ b : Fin n × Fin n, pp μ b * W (move R v H m h c s (a b.1, a b.2) w - move R v H m h c s (a b.1, a b.2) w') := by
  have := T.prob
  have e : ∀ y (a a' : E × E), lin 0 y (a - a') = lin m y a - lin m y a' := fun y a a' => by
    simp only [lin, Prod.fst_sub, Prod.snd_sub, sub_zero, inner_sub_right]; ring
  induction hW using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨z, rfl⟩ := hW
    simp only [e]
    have i := ((T.fixed_memLp (m := m) (c := c) (s := s) sH z w).sub (T.fixed_memLp (m := m) (c := c) (s := s) sH z w')).integrable_sq
    refine ⟨i, pair_sum (fun g hg => T.integrable_sq hg) hQ i (fun y => ?_) fun x => ?_⟩
    · have k := Submodule.sub_mem _ ((move_mem (R := R) (v := v) (m := m) (h := h) (c := c) (s := s) sH z w).1 y)
        ((move_mem (R := R) (v := v) (m := m) (h := h) (c := c) (s := s) sH z w').1 y)
      convert Submodule.mul_mem_mul k k using 1; funext x; exact sq _
    · have k := Submodule.sub_mem _ ((move_mem (R := R) (v := v) (m := m) (h := h) (c := c) (s := s) sH z w).2 x)
        ((move_mem (R := R) (v := v) (m := m) (h := h) (c := c) (s := s) sH z w').2 x)
      convert Submodule.mul_mem_mul k k using 1; funext y; exact sq _
  | zero => simp
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, ?_⟩
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ← hf.2, ← hg.2]
    exact integral_add hf.1 hg.1
  | smul t f _ hf =>
    refine ⟨hf.1.const_mul t, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← mul_sum, ← hf.2]
    exact integral_const_mul _ _

/-- The second moments stay finite. -/
theorem fin2_iterate (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {X : Measure (E × E)} (hX : Fin2 m X) (k : ℕ) :
    Fin2 m ((gen P R v H m h c s)^[k] X) := by
  have := T.prob
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    have mM := T.move_measurable (H := H) (m := m) (c := c) (s := s)
    exact ⟨(Measure.isProbabilityMeasure_map_iff mM.aemeasurable).mpr inferInstance, fun z =>
      (memLp_map_measure_iff (lin_meas z).aestronglyMeasurable mM.aemeasurable).mpr (T.move_memLp sH ih z).1⟩

omit [MeasurableSpace Ω] T [MeasurableSpace E] [BorelSpace E] in
theorem move_shift (b : Ω × Ω) (z : E × E) (ξ : E) : move R v H m h c s b (z, ξ) = move R v H m h c s b (z, 0) + (0, s • ξ) := by
  simp [move, stp]

theorem draw_measurable : Measurable fun q : (E × E) × (E × (Ω × Ω)) => move R v H m h c s q.2.2 (q.1, q.2.1) := by
  have mf : Measurable fun q : (E × E) × (E × (Ω × Ω)) => ((q.1, q.2.1), q.2.2) := by fun_prop
  have mg := T.move_measurable (H := H) (m := m) (c := c) (s := s)
  generalize move R v H m h c s = g at mg ⊢
  exact mg.comp mf

/-- The law after one step, with the draws of a step in the order refresh vector, halves. -/
theorem gen_eq (X : Measure (E × E)) [SFinite X] : gen P R v H m h c s X =
    (X.prod ((stdGaussian E).prod (P.prod P))).map fun q => move R v H m h c s q.2.2 (q.1, q.2.1) := by
  have := T.prob
  have e : X.prod ((stdGaussian E).prod (P.prod P)) = ((X.prod (stdGaussian E)).prod (P.prod P)).map MeasurableEquiv.prodAssoc :=
    Measure.prodAssoc_prod.symm
  rw [e, Measure.map_map T.draw_measurable MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- **Exactly one stationary law.** `μ i` and `a i` are weights and halves as in `finite`, and the damping compensates its own fluctuations.
-/
theorem stationary (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω}
    (hQ : ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P)
    {A J V : E →L[ℝ] E} {q : ℝ} (S : Step (pp μ) (Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1))) fun b => cutm (3 / 2) (R (a b.2)))
      A H J V h c s q) (s0 : 0 < s)
    (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ -
        chi (pp μ) (Ks (fun b : Fin n × Fin n => cutm (3 / 2) (R (a b.1))) fun b => cutm (3 / 2) (R (a b.2))) A e / (1 - q / 4)) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ MemLp id 2 μs ∧ gen P R v H m h c s μs = μs ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → gen P R v H m h c s μ' = μ' → μ' = μs := by
  have := T.prob
  obtain ⟨C, r, C0, r0, r1, hC⟩ := Ps_decay S s0 hχ
  obtain ⟨W, ρ, QW, ρ0, ρ1, low, sW, con⟩ := GsrWeight.weight_of_decay S.p0 C0 r0 r1 hC
  have mF := T.draw_measurable (H := H) (m := m) (c := c) (s := s)
  have con' : ∀ z z' : E × E, ∫⁻ u : E × (Ω × Ω), ENNReal.ofReal (W (move R v H m h c s u.2 (z, u.1) - move R v H m h c s u.2 (z', u.1)))
      ∂(stdGaussian E).prod (P.prod P) ≤ ENNReal.ofReal (ρ * W (z - z')) := fun z z' => by
    obtain ⟨i, e⟩ := T.sub_sum (m := m) (c := c) (s := s) sH hQ sW (z, 0) (z', 0)
    have sh : ∀ u : E × (Ω × Ω), move R v H m h c s u.2 (z, u.1) - move R v H m h c s u.2 (z', u.1) =
        move R v H m h c s u.2 (z, 0) - move R v H m h c s u.2 (z', 0) := fun u => by
      rw [move_shift u.2 z, move_shift u.2 z']; abel
    simp only [sh]
    have mD : Measurable fun b : Ω × Ω => ENNReal.ofReal (W (move R v H m h c s b (z, 0) - move R v H m h c s b (z', 0))) := by
      have k : ∀ w, Measurable fun b => move R v H m h c s b w := fun w =>
        (T.move_measurable (H := H) (m := m) (c := c) (s := s)).comp (g := fun q : ((E × E) × E) × (Ω × Ω) => move R v H m h c s q.2 q.1)
          (f := fun b => (w, b)) (measurable_const.prodMk measurable_id)
      exact (QW.cg.measurable.comp ((k _).sub (k _))).ennreal_ofReal
    refine ((measurePreserving_snd (μ := stdGaussian E) (ν := P.prod P)).lintegral_comp mD).trans_le ?_
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun b => QW.g0 _), e]
    exact ENNReal.ofReal_le_ofReal (con (fun b => move R v H m h c s (a b.1, a b.2) (z, 0) - move R v H m h c s (a b.1, a b.2) (z', 0))
        (z - z')
      fun b y => move_sub sH _ z z' 0 y)
  have fin : MemLp (fun u : E × (Ω × Ω) => move R v H m h c s u.2 ((m, 0), u.1) - (m, 0)) 2 ((stdGaussian E).prod (P.prod P)) := by
    have n : MemLp (fun u : E × (Ω × Ω) => (1 / 2 : ℝ) • (v u.2.1 + v u.2.2)) 2 ((stdGaussian E).prod (P.prod P)) :=
      (((T.lv.comp_fst P).add (T.lv.comp_snd P)).const_smul (1 / 2 : ℝ)).comp_snd _
    have g : MemLp (fun u : E × (Ω × Ω) => u.1) 2 ((stdGaussian E).prod (P.prod P)) :=
        (IsGaussian.memLp_two_id (μ := stdGaussian E)).comp_fst _
    have x1 := (ContinuousLinearMap.inl ℝ E E).comp_memLp' (n.const_smul (h / 2 * h))
    have x2 := (ContinuousLinearMap.inr ℝ E E).comp_memLp' ((n.const_smul (c * h)).add (g.const_smul s))
    refine (x1.add x2).ae_eq (.of_forall fun u => ?_)
    obtain ⟨k, hk⟩ : ∃ k, k = (1 / 2 : ℝ) • (v u.2.1 + v u.2.2) := ⟨_, rfl⟩
    have e : move R v H m h c s u.2 ((m, 0), u.1) = (m + (h / 2) • h • k, c • h • k + s • u.1) := by
      simp only [move, stp, ← hk, smul_zero, add_zero, sub_self, map_zero, neg_zero, zero_add]
    beta_reduce; rw [e]
    change ((h / 2 * h) • ((1 / 2 : ℝ) • (v u.2.1 + v u.2.2)), (0 : E)) + (0, (c * h) • ((1 / 2 : ℝ) • (v u.2.1 + v u.2.2)) + s • u.1) = _
    rw [← hk, mul_smul, mul_smul]
    simp
  obtain ⟨μs, pμ, l2, inv, uni⟩ := GsrLaw.one_law QW ρ0 ρ1 low mF (fun u => by simp only [move, stp]; fun_prop) con' fin
  exact ⟨μs, pμ, l2, (T.gen_eq μs).trans inv, fun μ' p' i' => uni μ' p' ((T.gen_eq μ').symm.trans i')⟩

end HalfLaw
end RTS.AnyError
