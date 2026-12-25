import RTS.Langevin.RadialOscillator.DampedOscillator
import RTS.Langevin.RadialOscillator.RadialLinearChain

/-!
# From the limit chain of the radial fluctuations to the damped oscillator (paper: `res:radial`)

`lin_limit`: in friction scaling, the stationary limit chain with the matrices `JJ` and `NN`, read at the steps `⌊τ/h⌋`,
converges for `h → 0` in finite-dimensional distributions to the stationary solution of `ϱ' = 2 w`, `w' = -ϱ - γ w + √(2 γ) B'`
with `γ = γₙ + γᵣ` and the start law `N(0, diag (2, 1))`.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Matrix Real
open scoped NNReal

namespace RTS.RadiusOscFdd

open RadiusOscLaw RadiusLinPath RadiusOscSmall RadiusOscEq LimitLinear RadiusProcess CoordPath
open Langevin (drift therm)
open CoordChain (γ2)
open CoordLangevin (wseq noise_seq)

/-- `diag (√2, 1)`. -/
noncomputable def Pm : Matrix (Fin 2) (Fin 2) ℝ := !![√2, 0; 0, 1]

/-- `diag (1/√2, 1)`. -/
noncomputable def Qm : Matrix (Fin 2) (Fin 2) ℝ := !![(√2)⁻¹, 0; 0, 1]

theorem PQ : Pm * Qm = 1 := by
  have := r0.ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Qm]

theorem QP : Qm * Pm = 1 := by
  have := r0.ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Qm]

theorem Pmt : Pmᵀ = Pm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem Qmt : Qmᵀ = Qm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem QPt : Qmᵀ * Pmᵀ = 1 := by rw [← transpose_mul, PQ, transpose_one]

/-- The start law `N(0, diag (2, 1))` of the oscillator. -/
noncomputable def oscStart : Measure (Fin 2 → ℝ) := LinearLaw.block ℝ Pm

instance : IsProbabilityMeasure oscStart := by unfold oscStart; infer_instance

theorem oscStart_cov : Pm * Pmᵀ = !![2, 0; 0, 1] := by
  rw [Pmt]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm]

theorem opL_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : F2) : opL (A * B) x = opL A (opL B x) := by
  change toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (A * B) x = _
  rw [map_mul]; rfl

theorem opL_one (x : F2) : opL 1 x = x := by
  change toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) 1 x = _
  rw [map_one]; rfl

theorem gk_mul {r : ℕ} (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin r) ℝ) : gk (A * b) = (gk b).map (opL A) := by
  have m : Measurable (opL A) := (opL A).continuous.measurable
  have ma : ∀ {n : ℕ} (c : Matrix (Fin 2) (Fin n) ℝ), Measurable (LinearLaw.act (E := ℝ) c) := fun c =>
    (LinearLaw.act (E := ℝ) c).continuous.measurable
  rw [gk, gk, LinearLaw.block, LinearLaw.block, Measure.map_map m toLp_meas, Measure.map_map (m.comp toLp_meas) (ma _),
    Measure.map_map toLp_meas (ma _)]
  congr 1
  funext x
  change WithLp.toLp 2 (LinearLaw.act (A * b) x) = opL A (WithLp.toLp 2 (LinearLaw.act b x))
  rw [opL_toLp, ← LinearLaw.act_mul]
  congr 1

/-- Change of coordinates in the limit chain. -/
theorem atS_conj {r m : ℕ} (A N : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin r) ℝ) (k : Fin m → ℕ) :
    (atS (Qm * A * Pm) (Qm * N) (Qm * b) k : Measure (Fin m → F2)).map (fun z q => opL Pm (z q)) = atS A N b k := by
  have mQ : Measurable (opL Qm) := (opL Qm).continuous.measurable
  have mP : Measurable fun (z : Fin m → F2) (q : Fin m) => opL Pm (z q) :=
    measurable_pi_iff.mpr fun q => (opL Pm).continuous.measurable.comp (measurable_pi_apply q)
  have m1 : Measurable fun (p : F2 × (ℕ → F2)) (q : Fin m) => run (G (opL (Qm * A * Pm))) p.1 p.2 (k q) :=
    measurable_pi_iff.mpr fun q => measurable_run (G_meas _) (k q)
  have m2 : Measurable fun (w : ℕ → F2) j => opL Qm (w j) := measurable_pi_iff.mpr fun j => mQ.comp (measurable_pi_apply j)
  have law : (gk (Qm * b)).prod (seqL (gk (Qm * N))) =
      ((gk b).prod (seqL (gk N))).map (Prod.map (opL Qm) fun (w : ℕ → F2) j => opL Qm (w j)) := by
    rw [← Measure.map_prod_map _ _ mQ m2]
    congr 1
    · exact gk_mul _ _
    · rw [seqL, seqL, infinitePi_map_pi (fun _ : ℕ => gk N) (f := fun _ x => opL Qm x) fun _ => mQ, gk_mul]
  have step : ∀ (z : F2) (w : ℕ → F2) (n : ℕ), run (G (opL (Qm * A * Pm))) (opL Qm z) (fun j => opL Qm (w j)) n =
      opL Qm (run (G (opL A)) z w n) := fun z w n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change G (opL (Qm * A * Pm)) (run (G (opL (Qm * A * Pm))) (opL Qm z) (fun j => opL Qm (w j)) n, opL Qm (w n)) =
        opL Qm (G (opL A) (run (G (opL A)) z w n, w n))
      rw [ih, G, G, map_add, ← opL_mul, ← opL_mul, Matrix.mul_assoc, PQ, Matrix.mul_one]
  change (((gk (Qm * b)).prod (seqL (gk (Qm * N)))).map _).map _ = ((gk b).prod (seqL (gk N))).map _
  rw [Measure.map_map mP m1, law, Measure.map_map (mP.comp m1) (mQ.prodMap m2)]
  congr 1
  funext p q
  change opL Pm (run (G (opL (Qm * A * Pm))) (opL Qm p.1) (fun j => opL Qm (p.2 j)) (k q)) = run (G (opL A)) p.1 p.2 (k q)
  rw [step, ← opL_mul, PQ, opL_one]

variable {γn γr : ℝ} {h σ T R : ℕ → ℝ}

theorem drift_conj (γ : ℝ) : (√2)⁻¹ • (Qm * AA γ * Pm) = drift (γ / √2) := by
  have h0 := r0.ne'
  have h2 := r2
  have e : (√2)⁻¹ * ((√2)⁻¹ * 2) = 1 := by field_simp; linear_combination -h2
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Qm, AA, drift, h0, e]
  ring

theorem conj_lim (H : LimitLinear.Regime γn γr h σ T R) :
    Tendsto (fun j => (√2 * h j)⁻¹ • (Qm * JJ (h j) (σ j) (T j) (R j) * Pm - 1)) atTop (𝓝 (drift ((γn + γr) / √2))) := by
  rw [← drift_conj]
  refine ((((J_lim H).const_mul Qm).mul_const Pm).const_smul (√2)⁻¹).congr fun j => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_inv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, QP]

theorem conj_stat {A N : Matrix (Fin 2) (Fin 2) ℝ} {r : ℕ} {b : Matrix (Fin 2) (Fin r) ℝ}
    (st : A * (b * bᵀ) * Aᵀ + N * Nᵀ = b * bᵀ) :
    Qm * A * Pm * (Qm * b * (Qm * b)ᵀ) * (Qm * A * Pm)ᵀ + Qm * N * (Qm * N)ᵀ = Qm * b * (Qm * b)ᵀ := by
  calc Qm * A * Pm * (Qm * b * (Qm * b)ᵀ) * (Qm * A * Pm)ᵀ + Qm * N * (Qm * N)ᵀ =
        Qm * A * (Pm * Qm) * (b * bᵀ) * (Qmᵀ * Pmᵀ) * Aᵀ * Qmᵀ + Qm * (N * Nᵀ) * Qmᵀ :=
            by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Qm * (A * (b * bᵀ) * Aᵀ + N * Nᵀ) * Qmᵀ := by
        rw [PQ, QPt]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Qm * b * (Qm * b)ᵀ := by rw [st]; simp only [transpose_mul, Matrix.mul_assoc]

theorem conj_cov (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) {r : ℕ → ℕ} {b : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
    (st : ∀ j, JJ (h j) (σ j) (T j) (R j) * (b j * (b j)ᵀ) * (JJ (h j) (σ j) (T j) (R j))ᵀ + NN (h j) (σ j) (T j) (R j) *
      (NN (h j) (σ j) (T j) (R j))ᵀ = b j * (b j)ᵀ) :
    Tendsto (fun j => Qm * b j * (Qm * b j)ᵀ) atTop (𝓝 ((1 : ℝ) • 1)) := by
  have l := S_lim H hγ (fun j => by rw [transpose_mul, transpose_transpose]) st
  have e : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Qm * !![2, 0; 0, 1] * Qmᵀ := by
    have h0 := r0.ne'
    have h2 := r2
    have e : (√2)⁻¹ * 2 * (√2)⁻¹ = 1 := by field_simp; linear_combination -h2
    rw [Qmt]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qm, e]
  rw [e]
  refine ((l.const_mul Qm).mul_const Qmᵀ).congr fun j => ?_
  simp only [transpose_mul, Matrix.mul_assoc]

section limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- The law, at the times `τ`, of a solution of the oscillator equation with the start law `N(0, diag (2, 1))`. -/
noncomputable def oscAt (Y : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ} (τ : Fin m → ℝ) :
    ProbabilityMeasure (Fin m → F2) :=
  ⟨(oscStart.prod P).map fun p q => WithLp.toLp 2 (Y p.1 p.2 (τ q)), inferInstance⟩

/-- The scaling of the start. -/
noncomputable def sc (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![√2 * z 0, z 1]

/-- The scaling as an equivalence. -/
noncomputable def scE : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun := sc
  invFun z := ![z 0 / √2, z 1]
  left_inv z := by
    have := r0.ne'
    funext i; fin_cases i <;> simp [sc]
  right_inv z := by
    have := r0.ne'
    funext i; fin_cases i <;> simp [sc]
    field_simp
  measurable_toFun := measurable_pi_iff.mpr fun i => by fin_cases i <;> simp [sc] <;> fun_prop
  measurable_invFun := measurable_pi_iff.mpr fun i => by fin_cases i <;> simp <;> fun_prop

theorem sc_meas : Measurable sc := scE.measurable

theorem oscStart_eq : oscStart = (therm 1).map sc := by
  have ma : ∀ {n : ℕ} (c : Matrix (Fin 2) (Fin n) ℝ), Measurable (LinearLaw.act (E := ℝ) c) := fun c =>
    (LinearLaw.act (E := ℝ) c).continuous.measurable
  rw [oscStart, therm, LinearLaw.block, LinearLaw.block, Measure.map_map sc_meas (ma _)]
  congr 1
  funext x i
  simp only [Function.comp_apply, sc, LinearLaw.act_apply]
  fin_cases i <;> simp [Pm, Fin.sum_univ_two]

/-- **The limit `h → 0`**: the limit chain at the steps `⌊τ/h⌋` tends to the stationary damped oscillator with natural
frequency `√2` and velocity damping `γ = γₙ + γᵣ`. -/
theorem lin_limit (H : LimitLinear.Regime γn γr h σ T R) (hγ : 0 < γn + γr) (hB : IsBrownianReal B P)
    {Y : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hY : IsOsc (γn + γr) B P Y) {r : ℕ → ℕ} {b : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
    (st : ∀ j, JJ (h j) (σ j) (T j) (R j) * (b j * (b j)ᵀ) * (JJ (h j) (σ j) (T j) (R j))ᵀ + NN (h j) (σ j) (T j) (R j) *
      (NN (h j) (σ j) (T j) (R j))ᵀ = b j * (b j)ᵀ) {m : ℕ} {τ : Fin m → ℝ} (hτ : ∀ q, 0 ≤ τ q) :
    Tendsto (fun j => atS (JJ (h j) (σ j) (T j) (R j)) (NN (h j) (σ j) (T j) (R j)) (b j) fun q => ⌊τ q / h j⌋₊) atTop
      (𝓝 (oscAt Y P τ)) := by
  have hσ : √(√2 * (γn + γr)) ^ 2 = 2 * ((γn + γr) / √2) * 1 := by
    have h0 := r0.ne'
    rw [sq_sqrt (by have := r0; positivity)]
    field_simp
    linear_combination r2
  have L := LinChainFdd.fdd_limit zero_le_one hσ (BB_brownian hB) (isOsc_solution hγ.le hY) noise_seq
    (fun j => mul_pos r0 (H.h_pos j)) (by simpa using H.h_lim.const_mul (√2)) (conj_lim H) (fun j => conj_stat (st j))
        (conj_cov H hγ st)
    (τ := fun q => √2 * τ q) (fun q => mul_nonneg r0.le (hτ q))
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin m × Fin 2) → Fin m → F2, g = fun x q =>
      opL Pm (WithLp.toLp 2 fun a => x.ofLp (q, a)) :=
    ⟨_, rfl⟩
  have cg : Continuous g := by
    rw [hg]
    exact continuous_pi fun q => (opL Pm).continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (continuous_apply (q, a)).comp (PiLp.continuous_ofLp 2 _)))
  have L2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L.tendsto cg
  have e2 : oscAt Y P τ = ((((therm 1).prod P).map fun p : (Fin 2 → ℝ) × Ω =>
      WithLp.toLp 2 fun q : Fin m × Fin 2 => toL Y p.1 p.2 (√2 * τ q.1) q.2).toProbabilityMeasure).map g := by
    refine Subtype.ext ?_
    change (oscStart.prod P).map (fun p q => WithLp.toLp 2 (Y p.1 p.2 (τ q))) =
        (((therm 1).prod P).map fun p : (Fin 2 → ℝ) × Ω =>
      WithLp.toLp 2 fun q : Fin m × Fin 2 => toL Y p.1 p.2 (√2 * τ q.1) q.2).map g
    rw [AEMeasurable.map_map_of_aemeasurable cg.measurable.aemeasurable L.aemeasurable_limit]
    have e : (g ∘ fun p : (Fin 2 → ℝ) × Ω => WithLp.toLp 2 fun q : Fin m × Fin 2 => toL Y p.1 p.2 (√2 * τ q.1) q.2) =
        (fun (p : (Fin 2 → ℝ) × Ω) (q : Fin m) => (WithLp.toLp 2 (Y p.1 p.2 (τ q)) : F2)) ∘ Prod.map sc id := by
      funext p q
      rw [hg]
      change opL Pm (WithLp.toLp 2 fun a => toL Y p.1 p.2 (√2 * τ q) a) = WithLp.toLp 2 (Y (sc p.1) p.2 (τ q))
      have h0 := r0.ne'
      ext i
      rw [opL_apply]
      fin_cases i
      · simp [toL, Pm, sc, mul_div_cancel_left₀ _ h0, mul_div_cancel₀ _ h0]
      · simp [toL, Pm, sc, mul_div_cancel_left₀ _ h0]
    rw [e]
    have k : AEMeasurable (fun (p : (Fin 2 → ℝ) × Ω) (q : Fin m) => (WithLp.toLp 2 (Y p.1 p.2 (τ q)) : F2))
        (((therm 1).prod P).map (Prod.map sc id)) := by
      have em := (scE.prodCongr (MeasurableEquiv.refl Ω)).measurableEmbedding
      refine (em.aemeasurable_map_iff (μ := (therm 1).prod P)).mpr ?_
      have k0 := cg.measurable.aemeasurable.comp_aemeasurable L.aemeasurable_limit
      rw [e] at k0
      exact k0
    rw [← AEMeasurable.map_map_of_aemeasurable k (sc_meas.prodMap measurable_id).aemeasurable]
    rw [← Measure.map_prod_map _ _ sc_meas measurable_id, Measure.map_id, ← oscStart_eq]
  rw [e2]
  refine L2.congr fun j => ?_
  refine Subtype.ext ?_
  have mP : Measurable fun (z : Fin m → F2) (q : Fin m) => opL Pm (z q) :=
    measurable_pi_iff.mpr fun q => (opL Pm).continuous.measurable.comp (measurable_pi_apply q)
  have mR : AEMeasurable (fun (p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ)) (q : Fin m) =>
      (WithLp.toLp 2 (LinChain.run (Qm * JJ (h j) (σ j) (T j) (R j) * Pm)
      (Qm * NN (h j) (σ j) (T j) (R j)) wseq p.1 p.2 ⌊τ q / h j⌋₊) : F2)) ((LinearLaw.block ℝ (Qm * b j)).prod (seqL γ2)) :=
    aemeasurable_pi_iff.mpr fun q => toLp_meas.comp_aemeasurable (LinChain.measurable_run _ _ noise_seq _ _)
  change ((((LinearLaw.block ℝ (Qm * b j)).prod (seqL γ2)).map fun p => WithLp.toLp 2 fun q : Fin m × Fin 2 =>
    LinChain.run (Qm * JJ (h j) (σ j) (T j) (R j) * Pm) (Qm * NN (h j) (σ j) (T j) (R j)) wseq p.1 p.2
      ⌊√2 * τ q.1 / (√2 * h j)⌋₊ q.2).map g) = _
  have cj := atS_conj (JJ (h j) (σ j) (T j) (R j)) (NN (h j) (σ j) (T j) (R j)) (b j) fun q => ⌊τ q / h j⌋₊
  rw [atS_eq, AEMeasurable.map_map_of_aemeasurable mP.aemeasurable mR] at cj
  rw [AEMeasurable.map_map_of_aemeasurable cg.measurable.aemeasurable (L.forall_aemeasurable j)]
  refine Eq.trans ?_ cj
  congr 1
  funext p q
  rw [hg]
  change opL Pm (WithLp.toLp 2 (LinChain.run (Qm * JJ (h j) (σ j) (T j) (R j) * Pm) (Qm * NN (h j) (σ j) (T j) (R j)) wseq p.1
      p.2
      ⌊√2 * τ q / (√2 * h j)⌋₊)) = opL Pm (WithLp.toLp 2 (LinChain.run (Qm * JJ (h j) (σ j) (T j) (R j) * Pm)
      (Qm * NN (h j) (σ j) (T j) (R j)) wseq p.1 p.2 ⌊τ q / h j⌋₊))
  rw [mul_div_mul_left _ _ r0.ne']

end limit

end RTS.RadiusOscFdd
