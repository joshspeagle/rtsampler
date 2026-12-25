import RTS.Bias.Overdamped.OverdampedDensityBounds

/-!
# Derivatives of all orders of the chain in its start (paper: `prop:langevin-poisson`)

`main_estimate`: for a schedule with bounds, all derivatives at `w = 0` of the expectation from the start `z + w` are bounded, with constants that do not
depend on the step size.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.OverSmooth

open ShiftedNoise OverChain DerivNorm SmoothTools OverBounds
open ChainBounds (Force exp_sum_le)
open ChainSmooth (pow_le_exp lintegral_exp_norm exp_norm_sum)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {S : ℕ → ℝ}

theorem Lam_zero (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ) (o : ℕ → E) :
    Lam s h a z 0 n o = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have : eta s h a j (pth s h z j o) 0 = 0 := by simp [eta]
  rw [this]; simp

theorem Lam_le (h : ℝ) (a : ℕ → ℝ) (z w : E) (n : ℕ) (o : ℕ → E) :
    Lam s h a z w n o ≤ -Mar s h a z n o w := by
  rw [Lam_eq]
  have : 0 ≤ Qua s h a z n o w := sum_nonneg fun j _ =>
    mul_nonneg (by norm_num) real_inner_self_nonneg
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
theorem Mar_exp (hs : Force s S) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (h : ℝ) (a : ℕ → ℝ) (z : E), 0 < h → n * h ≤ 1 →
      Good n h a →
      ∫⁻ o, ENNReal.ofReal (exp (t * dn k (Mar s h a z n o) 0)) ∂PN E ≤ ENNReal.ofReal B := by
  choose C hC0 hC using fun i => multilinear_basis (Z := E) i
  let b := Module.finBasis ℝ E
  let I : Finset (Σ i : ℕ, (Fin i → Fin (Module.finrank ℝ E))) :=
    (range (k + 1)).sigma fun _ => univ
  let R : (Σ i : ℕ, (Fin i → Fin (Module.finrank ℝ E))) → ℝ := fun σ =>
    2 * exp ((|I.card * t * C σ.1| * Ce S σ.1 * ∏ l, ‖b (σ.2 l)‖) ^ 2)
  have R0 : ∀ σ, 0 ≤ R σ := fun σ => by simp only [R]; positivity
  refine ⟨1 + ∑ σ ∈ I, R σ, add_nonneg zero_le_one (sum_nonneg fun σ _ => R0 σ), ?_⟩
  intro n h a z h0 hn hG
  have p : ∀ o, exp (t * dn k (Mar s h a z n o) 0) ≤ 1 + ∑ σ ∈ I, exp (I.card * t * C σ.1 *
      |iteratedFDeriv ℝ σ.1 (Mar s h a z n o) 0 fun l => b (σ.2 l)|) := by
    intro o
    have q : t * dn k (Mar s h a z n o) 0 ≤ ∑ σ ∈ I, t * (C σ.1 *
        |iteratedFDeriv ℝ σ.1 (Mar s h a z n o) 0 fun l => b (σ.2 l)|) := by
      rw [← mul_sum, sum_sigma]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) ht
      simp only [← mul_sum]; exact hC i _
    refine (exp_le_exp.mpr q).trans ((exp_sum_le I _).trans (le_of_eq ?_))
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    congr 1; ring
  calc _ ≤ ∫⁻ o, (1 + ∑ σ ∈ I, ENNReal.ofReal (exp (I.card * t * C σ.1 *
        |iteratedFDeriv ℝ σ.1 (Mar s h a z n o) 0 fun l => b (σ.2 l)|))) ∂PN E := by
        refine lintegral_mono fun o => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg fun σ _ => (exp_pos _).le,
          ← ENNReal.ofReal_add zero_le_one (sum_nonneg fun σ _ => (exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (p o)
    _ = 1 + ∑ σ ∈ I, ∫⁻ o, ENNReal.ofReal (exp (I.card * t * C σ.1 *
        |iteratedFDeriv ℝ σ.1 (Mar s h a z n o) 0 fun l => b (σ.2 l)|)) ∂PN E := by
        have mm : ∀ σ : (Σ i : ℕ, (Fin i → Fin (Module.finrank ℝ E))), Measurable fun o =>
            ENNReal.ofReal (exp (I.card * t * C σ.1 *
              |iteratedFDeriv ℝ σ.1 (Mar s h a z n o) 0 fun l => b (σ.2 l)|)) := fun σ => by
          have m1 := stronglyMeasurable_iteratedFDeriv (F := fun o w => Mar s h a z n o w)
            (fun w => (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).inner
              ((measurable_eta hs.smooth.continuous z w j).mono (past_le j) le_rfl)).stronglyMeasurable)
            (fun o => contDiff_Mar hs h a z n o) σ.1 0
          have m2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin σ.1 => E) ℝ
            fun l => b (σ.2 l)).continuous.comp_stronglyMeasurable m1
          exact ((continuous_abs.measurable.comp m2.measurable).const_mul _).exp.ennreal_ofReal
        rw [lintegral_add_left measurable_const, lintegral_finsetSum _ fun σ _ => mm σ]
        simp
    _ ≤ 1 + ∑ σ ∈ I, ENNReal.ofReal (R σ) := by
        gcongr with σ _
        exact entry_exp hs h0 hn hG z σ.1 _ _
    _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg fun σ _ => R0 σ,
          ← ENNReal.ofReal_add zero_le_one (sum_nonneg fun σ _ => R0 σ)]

variable (E) in
set_option maxHeartbeats 1000000 in
/-- All derivatives of the expectation from a moved start. `φ z' w` stands for the test function at
the end point `z'` moved by the end of the schedule. -/
theorem main_estimate (hs : Force s S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : ℝ) (a : ℕ → ℝ) (z : E), 0 < h → h ≤ 1 →
      n * h ≤ 1 → Good n h a → ∀ (φ : E → E → ℝ) (W : E → ℝ) (W₁ : ℕ → E → ℝ) (Y : ℝ),
      (∀ w, Measurable fun z' => φ z' w) → (∀ z', ContDiff ℝ ∞ (φ z')) → Measurable W → (∀ i, Measurable (W₁ i)) →
      (∀ z', dn k (φ z') 0 ≤ W z') →
      (∀ i z', ∀ w ∈ Metric.ball (0 : E) 1, dn i (φ z') w ≤ W₁ i z') →
      (∀ i, ∫⁻ o, ENNReal.ofReal (W₁ i (pth s h z n o) ^ 2) ∂PN E < ⊤) → 0 < Y →
      ∫⁻ o, ENNReal.ofReal (W (pth s h z n o) ^ 2) ∂PN E ≤ ENNReal.ofReal (Y ^ 2) →
      ContDiffAt ℝ ∞ (fun w => ∫ o, exp (Lam s h a z w n o) * φ (pth s h z n o) w ∂PN E) 0 ∧
      dn k (fun w => ∫ o, exp (Lam s h a z w n o) * φ (pth s h z n o) w ∂PN E) 0 ≤ C * Y := by
  obtain ⟨B, B0, hB⟩ := Mar_exp E hs k 2 (by norm_num)
  let q : ℕ → ℝ := fun i => (i + 1) * 2 ^ i * ((i + 1) * i.factorial * i.factorial)
  have q0 : ∀ i, 0 ≤ q i := fun i => by simp only [q]; positivity
  let e1 := exp (2 * (1 + Cq S k)) * B
  have e10 : 0 ≤ e1 := by simp only [e1]; positivity
  refine ⟨(k + 1) * (q k * (e1 + 1)), by have := q0 k; positivity, ?_⟩
  intro n h a z h0 h1 hn hG φ W W₁ Y mφ cφ mW mW₁ hW hA hW₁ Y0 hY
  have cL := fun o => contDiff_Lam hs h a z n o
  have cG : ∀ o, ContDiff ℝ ∞ fun w => exp (Lam s h a z w n o) * φ (pth s h z n o) w := fun o =>
    (Real.contDiff_exp.comp (cL o)).mul (cφ _)
  have mp : Measurable (pth s h z n) := (measurable_pth hs.smooth.continuous z n).mono (past_le n) le_rfl
  have mG : ∀ w, Measurable fun o => exp (Lam s h a z w n o) * φ (pth s h z n o) w := fun w =>
    ((measurable_Lam hs.smooth.continuous z w n).mono (past_le n) le_rfl).exp.mul ((mφ w).comp mp)
  -- a pointwise bound for the derivatives of the product
  have pt : ∀ i o w, dn i (fun w => exp (Lam s h a z w n o) * φ (pth s h z n o) w) w ≤
      q i * (exp (Lam s h a z w n o) * exp (1 + dn i (fun w => Lam s h a z w n o) w)) *
        dn i (φ (pth s h z n o)) w := by
    intro i o w
    have d0 := dn_nonneg i (fun w => Lam s h a z w n o) w
    have d1 := dn_nonneg i (φ (pth s h z n o)) w
    refine (dn_mul (Real.contDiff_exp.comp (cL o)) (cφ _) i w).trans ?_
    have x1 := (dn_exp (cL o) i w).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_exp d0 i) (exp_pos _).le) (by positivity))
    calc _ ≤ (i + 1) * 2 ^ i * (((i + 1) * i.factorial * (exp (Lam s h a z w n o) *
          (i.factorial * exp (1 + dn i (fun w => Lam s h a z w n o) w)))) *
          dn i (φ (pth s h z n o)) w) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right x1 d1) (by positivity)
      _ = _ := by simp only [q]; ring
  -- domination
  let A : ℕ → ℝ := fun _ => 1
  have A0 : ∀ i, 0 ≤ A i := fun _ => zero_le_one
  have hA : ∀ i z', ∀ w ∈ Metric.ball (0 : E) 1, dn i (φ z') w ≤ A i * W₁ i z' := fun i z' w hw => by rw [one_mul]; exact hA i z' w hw
  have dom : ∀ i, ∃ (Q : ℝ) (T : ℝ), 0 ≤ Q ∧ ∀ o, ∀ w ∈ Metric.ball (0 : E) 1,
      ‖iteratedFDeriv ℝ i (fun w => exp (Lam s h a z w n o) * φ (pth s h z n o) w) w‖ ≤
        Q * (exp (T * ∑ j ∈ range n, ‖o j‖) + W₁ i (pth s h z n o) ^ 2) := by
    intro i
    have C0 := Ce_nonneg hs i
    have Cq0 : 0 ≤ Cq S i := by unfold Cq; positivity
    refine ⟨q i * exp (1 + Cq S i * 4) * A i, 2 * (4 * ((i + 1) * Ce S i)),
      by have := q0 i; have := A0 i; positivity, ?_⟩
    intro o w hw
    have w1 : 1 + ‖w‖ ≤ 2 := by have := mem_ball_zero_iff.mp hw; linarith
    have w0 := norm_nonneg w
    set G₀ := ∑ j ∈ range n, ‖o j‖ with hG₀
    have G0 : 0 ≤ G₀ := sum_nonneg fun _ _ => norm_nonneg _
    have m1 : dn i (Mar s h a z n o) w ≤ (i + 1) * Ce S i * 2 * G₀ :=
      (Mar_crude hs h0 h1 hG z o i w).trans (by gcongr)
    have m2 : dn i (Qua s h a z n o) w ≤ Cq S i * 4 :=
      (Qua_bound hs h0 hn hG z o i w).trans (by
        have : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith
        gcongr)
    have m3 : Lam s h a z w n o ≤ (i + 1) * Ce S i * 2 * G₀ :=
      (Lam_le h a z w n o).trans ((neg_le_abs _).trans ((norm_le_dn i _ w).trans m1))
    have m4 := (dn_Lam hs h a z n o i w).trans (add_le_add m1 m2)
    refine (le_dn le_rfl _ w).trans ((pt i o w).trans ?_)
    have x : exp (Lam s h a z w n o) * exp (1 + dn i (fun w => Lam s h a z w n o) w) ≤
        exp (1 + Cq S i * 4) * exp (4 * ((i + 1) * Ce S i) * G₀) := by
      rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    have y := hA i (pth s h z n o) w hw
    have d1 := dn_nonneg i (φ (pth s h z n o)) w
    have sqe : exp (2 * (4 * ((i + 1) * Ce S i)) * G₀) = exp (4 * ((i + 1) * Ce S i) * G₀) ^ 2 := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [sqe]
    generalize exp (4 * ((i + 1) * Ce S i) * G₀) = u at x ⊢
    calc _ ≤ q i * (exp (1 + Cq S i * 4) * u) * (A i * W₁ i (pth s h z n o)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left x (q0 i)) y d1 ?_
          exact mul_nonneg (q0 i) ((mul_pos (exp_pos _) (exp_pos _)).le.trans x)
      _ = (q i * exp (1 + Cq S i * 4) * A i) * (u * W₁ i (pth s h z n o)) := by ring
      _ ≤ _ := by
          have := q0 i; have := A0 i
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (u - W₁ i (pth s h z n o)), sq_nonneg u,
            sq_nonneg (W₁ i (pth s h z n o))]
  choose Q T Q0 hQ using dom
  have hi : ∀ i, Integrable (fun o => Q i * (exp (T i * ∑ j ∈ range n, ‖o j‖) +
      W₁ i (pth s h z n o) ^ 2)) (PN E) := by
    intro i
    have ms : Measurable fun o : ℕ → E => ∑ j ∈ range n, ‖o j‖ :=
      Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).norm
    have i1 : Integrable (fun o : ℕ → E => Real.exp (T i * ∑ j ∈ range n, ‖o j‖)) (PN E) := by
      refine ⟨(ms.const_mul (T i)).exp.aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (Real.exp_pos _).le)).mpr
        (exp_norm_sum (T i) n)
    have i2 : Integrable (fun o : ℕ → E => W₁ i (pth s h z n o) ^ 2) (PN E) := by
      refine ⟨(((mW₁ i).comp mp).pow_const 2).aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => sq_nonneg _)).mpr (hW₁ i)
    exact (i1.add i2).const_mul _
  obtain ⟨sm, der⟩ := smooth_integral (μ := PN E)
    (F := fun o w => exp (Lam s h a z w n o) * φ (pth s h z n o) w) mG cG hi (x := 0) hQ
  refine ⟨sm, ?_⟩
  rw [mul_assoc]
  refine dn_le fun i hik => ?_
  rw [der i]
  -- the value at `w = 0`
  have at0 : ∀ o, ‖iteratedFDeriv ℝ i (fun w => exp (Lam s h a z w n o) *
      φ (pth s h z n o) w) 0‖ ≤ q k * (Y * (exp (2 * (1 + Cq S k)) *
        exp (2 * dn k (Mar s h a z n o) 0)) + W (pth s h z n o) ^ 2 * Y⁻¹) := by
    intro o
    refine (le_dn hik _ 0).trans ((pt k o 0).trans ?_)
    rw [Lam_zero, exp_zero, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (q0 k)
    have m2 := Qua_bound hs h0 hn hG z o k 0
    rw [norm_zero, add_zero, one_pow, mul_one] at m2
    have m4 := (dn_Lam hs h a z n o k 0).trans (add_le_add le_rfl m2)
    have x : exp (1 + dn k (fun w => Lam s h a z w n o) 0) ≤
        exp ((1 + Cq S k) + dn k (Mar s h a z n o) 0) := exp_le_exp.mpr (by linarith)
    have sqe : exp (2 * (1 + Cq S k)) * exp (2 * dn k (Mar s h a z n o) 0) =
        exp ((1 + Cq S k) + dn k (Mar s h a z n o) 0) ^ 2 := by
      rw [← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [sqe]
    have d1 := dn_nonneg k (φ (pth s h z n o)) 0
    have y := hW (pth s h z n o)
    have u0 := exp_pos ((1 + Cq S k) + dn k (Mar s h a z n o) 0)
    generalize exp ((1 + Cq S k) + dn k (Mar s h a z n o) 0) = u at x u0 ⊢
    generalize W (pth s h z n o) = v at y ⊢
    calc _ ≤ u * v := mul_le_mul x y d1 u0.le
      _ ≤ _ := by
          have e : Y * u ^ 2 + v ^ 2 * Y⁻¹ - u * v = Y⁻¹ * ((Y * u - v / 2) ^ 2 + 3 / 4 * v ^ 2) := by
            field_simp; ring
          have : 0 ≤ Y⁻¹ * ((Y * u - v / 2) ^ 2 + 3 / 4 * v ^ 2) := by positivity
          linarith
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by have := q0 k; positivity) ?_
  have mE : Measurable fun o => ENNReal.ofReal (exp (2 * dn k (Mar s h a z n o) 0)) := by
    refine Measurable.ennreal_ofReal (Measurable.exp (Measurable.const_mul ?_ 2))
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (stronglyMeasurable_iteratedFDeriv (F := fun o w => Mar s h a z n o w)
      (fun w => (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).inner
        ((measurable_eta hs.smooth.continuous z w j).mono (past_le j) le_rfl)).stronglyMeasurable)
      (fun o => contDiff_Mar hs h a z n o) i 0).norm.measurable
  calc _ ≤ ∫⁻ o, ENNReal.ofReal (q k) * (ENNReal.ofReal (Y * exp (2 * (1 + Cq S k))) *
        ENNReal.ofReal (exp (2 * dn k (Mar s h a z n o) 0)) +
          ENNReal.ofReal (W (pth s h z n o) ^ 2) * ENNReal.ofReal Y⁻¹) ∂PN E := by
        refine lintegral_mono fun o => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (q0 k)]
        exact ENNReal.ofReal_le_ofReal ((at0 o).trans (le_of_eq (by ring)))
    _ = ENNReal.ofReal (q k) * (ENNReal.ofReal (Y * exp (2 * (1 + Cq S k))) *
        ∫⁻ o, ENNReal.ofReal (exp (2 * dn k (Mar s h a z n o) 0)) ∂PN E +
          (∫⁻ o, ENNReal.ofReal (W (pth s h z n o) ^ 2) ∂PN E) * ENNReal.ofReal Y⁻¹) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (mE.const_mul _),
          lintegral_const_mul _ mE, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (q k) * (ENNReal.ofReal (Y * exp (2 * (1 + Cq S k))) * ENNReal.ofReal B +
          ENNReal.ofReal (Y ^ 2) * ENNReal.ofReal Y⁻¹) := by
        gcongr
        exact hB n h a z h0 hn hG
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (q0 k)]
        congr 1; simp only [e1]; field_simp

end RTS.OverSmooth