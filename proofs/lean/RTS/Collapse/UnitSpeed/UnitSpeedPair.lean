import RTS.Collapse.UnitSpeed.UnitSpeedDensity

/-!
# Coupling the unit-speed step with the step that keeps the Gaussian law (finite step, `thm:unit-speed`)

Both chains use the same noise. Their difference is multiplied by the contraction `T`, after the error of the speed has been added
to the velocity. That error is bounded in mean square by a constant that does not depend on the dimension.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalPair

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalStep SphereDirectionalLinear SphereDirectionalAC

section abstract_part

variable {S₁ S₂ Ω : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] [MeasurableSpace Ω]

/-- Two chains driven by the same noise. -/
def both (Φ₁ : S₁ × Ω → S₁) (Φ₂ : S₂ × Ω → S₂) (p : (S₁ × S₂) × Ω) : S₁ × S₂ := (Φ₁ (p.1.1, p.2), Φ₂ (p.1.2, p.2))

variable {Φ₁ : S₁ × Ω → S₁} {Φ₂ : S₂ × Ω → S₂} {N : Measure Ω} [IsProbabilityMeasure N]

theorem both_meas (m1 : Measurable Φ₁) (m2 : Measurable Φ₂) : Measurable (both Φ₁ Φ₂) :=
  (m1.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (m2.comp (measurable_fst.snd.prodMk measurable_snd))

theorem both_fst (m1 : Measurable Φ₁) (m2 : Measurable Φ₂) (l : Measure (S₁ × S₂)) [IsProbabilityMeasure l] :
    (law (both Φ₁ Φ₂) N l).map Prod.fst = law Φ₁ N (l.map Prod.fst) := by
  have : IsProbabilityMeasure (l.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := Measure.map_prod_map l N measurable_fst (measurable_id (α := Ω))
  rw [Measure.map_id] at h
  rw [law, law, h, Measure.map_map measurable_fst (both_meas m1 m2), Measure.map_map m1 (measurable_fst.prodMap measurable_id)]
  rfl

theorem both_snd (m1 : Measurable Φ₁) (m2 : Measurable Φ₂) (l : Measure (S₁ × S₂)) [IsProbabilityMeasure l] :
    (law (both Φ₁ Φ₂) N l).map Prod.snd = law Φ₂ N (l.map Prod.snd) := by
  have : IsProbabilityMeasure (l.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := Measure.map_prod_map l N measurable_snd (measurable_id (α := Ω))
  rw [Measure.map_id] at h
  rw [law, law, h, Measure.map_map measurable_snd (both_meas m1 m2), Measure.map_map m2 (measurable_snd.prodMap measurable_id)]
  rfl

/-- The coupled law after `n` steps from independent stationary states. Its two marginals are the stationary laws. -/
theorem marg {μ : Measure S₁} {ν : Measure S₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m1 : Measurable Φ₁)
    (m2 : Measurable Φ₂) (h1 : Stat Φ₁ N μ) (h2 : Stat Φ₂ N ν) (n : ℕ) :
    IsProbabilityMeasure ((law (both Φ₁ Φ₂) N)^[n] (μ.prod ν)) ∧ ((law (both Φ₁ Φ₂) N)^[n] (μ.prod ν)).map Prod.fst = μ ∧
      ((law (both Φ₁ Φ₂) N)^[n] (μ.prod ν)).map Prod.snd = ν := by
  induction n with
  | zero => exact ⟨by simpa using inferInstanceAs (IsProbabilityMeasure (μ.prod ν)),
      by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩
  | succ n ih =>
    obtain ⟨i, a, b⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨prob_law (both_meas m1 m2), by rw [both_fst m1 m2, a]; exact h1, by rw [both_snd m1 m2, b]; exact h2⟩

/-- A recursion with factor below one. -/
theorem recur {a : ℕ → ℝ≥0∞} {ρ B : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1) (B0 : 0 ≤ B)
    (h : ∀ n, a (n + 1) ≤ ENNReal.ofReal ρ * a n + ENNReal.ofReal B) (n : ℕ) :
    a n ≤ ENNReal.ofReal (ρ ^ n) * a 0 + ENNReal.ofReal (B / (1 - ρ)) := by
  have q : 0 < 1 - ρ := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    refine (h n).trans ((add_le_add_left (mul_le_mul_right ih _) _).trans (le_of_eq ?_))
    have e : B / (1 - ρ) = ρ * (B / (1 - ρ)) + B := by field_simp; ring
    conv_rhs => rw [e]
    rw [ENNReal.ofReal_add (by positivity) B0, ENNReal.ofReal_mul r0, pow_succ', ENNReal.ofReal_mul r0]
    ring

/-- After enough steps the start is forgotten. -/
theorem forget {ρ t : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1) (t0 : 0 < t) {A : ℝ≥0∞} (hA : A ≠ ∞) :
    ∃ n₀, ∀ n ≥ n₀, ENNReal.ofReal (ρ ^ n) * A ≤ ENNReal.ofReal t := by
  have l : Filter.Tendsto (fun n : ℕ => ρ ^ n * A.toReal) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).mul_const A.toReal
  obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.mp (l.eventually_lt_const t0)
  refine ⟨n₀, fun n h => ?_⟩
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hn n h).le

end abstract_part

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {h c s ζ : ℝ} {Z P R : E →L[ℝ] E}

/-- The step with the usual refresh of the velocity, `v ↦ c v + τ s ξ`. -/
noncomputable def Pg (h c s : ℝ) (P R : E →L[ℝ] E) (p : (E × E) × (E × E)) : E × E :=
  kstep h (fun _ => P) (fun _ => R) (p.1.1, c • p.1.2 + (ta h * s) • p.2.1) p.2.2

theorem Pg_meas (A : Con h c s ζ Z P R) : Measurable (Pg h c s P R) :=
  (kstep_meas A.par).comp ((measurable_fst.fst.prodMk (by fun_prop)).prodMk measurable_snd.snd)

/-- The Gaussian law is stationary for the usual refresh. -/
theorem Pg_stat (A : Con h c s ζ Z P R) : Stat (Pg h c s P R) (NN E) (Pi0 E h) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lint_law (Pg_meas A) hf]
  let g : E × E → ℝ≥0∞ := fun z => ∫⁻ g, f (kstep h (fun _ => P) (fun _ => R) z g) ∂stdGaussian E
  have mg : Measurable g := (hf.comp (kstep_meas A.par)).lintegral_prod_right'
  have ms : Measurable fun x : E => ta h • x := by fun_prop
  have two : ∀ z : E × E, Op (Pg h c s P R) (NN E) f z = ∫⁻ ξ, g (z.1, c • z.2 + (ta h * s) • ξ) ∂stdGaussian E := fun z => by
    have m : Measurable fun w : E × E => f (Pg h c s P R (z, w)) := (hf.comp (Pg_meas A)).comp measurable_prodMk_left
    exact lintegral_prod (μ := stdGaussian E) (ν := stdGaussian E) (fun w : E × E => f (Pg h c s P R (z, w))) m.aemeasurable
  have mO := measurable_Op (N := NN E) (Pg_meas A) hf
  have one : ∀ x : E, ∫⁻ ζ, Op (Pg h c s P R) (NN E) f (x, ta h • ζ) ∂stdGaussian E = ∫⁻ w, g (x, ta h • w) ∂stdGaussian E :=
      fun x => by
    have mG : Measurable fun w : E => g (x, ta h • w) := mg.comp (by fun_prop)
    have mm1 : Measurable fun p : E × E => ENNReal.ofReal (SphereDirectionalMehler.mm c s p.1 p.2) * g (x, ta h • p.2) :=
      (ENNReal.measurable_ofReal.comp (SphereDirectionalMehler.measurable_mm c s)).mul (mG.comp measurable_snd)
    calc _ = ∫⁻ ζ, ∫⁻ ξ, g (x, ta h • (c • ζ + s • ξ)) ∂stdGaussian E ∂stdGaussian E := lintegral_congr fun ζ => by
          rw [two]; refine lintegral_congr fun ξ => ?_
          congr 2; module
      _ = ∫⁻ ζ, ∫⁻ w, ENNReal.ofReal (SphereDirectionalMehler.mm c s ζ w) * g (x, ta h • w) ∂stdGaussian E ∂stdGaussian E :=
          lintegral_congr fun ζ => SphereDirectionalMehler.mehler A.s0 A.cs ζ mG
      _ = ∫⁻ w, ∫⁻ ζ, ENNReal.ofReal (SphereDirectionalMehler.mm c s ζ w) * g (x, ta h • w) ∂stdGaussian E ∂stdGaussian E :=
          lintegral_lintegral_swap mm1.aemeasurable
      _ = _ := lintegral_congr fun w => by
          rw [lintegral_mul_const _ (by have := SphereDirectionalMehler.measurable_mm (E := E) c s; fun_prop),
            SphereDirectionalMehler.total A.s0 A.cs, one_mul]
  rw [← kstep_inv A.par hf]
  change _ = ∫⁻ z, g z ∂Pi0 E h
  rw [Pi0, lintegral_prod _ mO.aemeasurable, lintegral_prod _ mg.aemeasurable]
  refine lintegral_congr fun x => ?_
  have l1 := lintegral_map (μ := stdGaussian E) (f := fun y => Op (Pg h c s P R) (NN E) f (x, y))
      (mO.comp measurable_prodMk_left) ms
  have l2 := lintegral_map (μ := stdGaussian E) (f := fun y => g (x, y)) (mg.comp measurable_prodMk_left) ms
  exact l1.trans ((one x).trans l2.symm)

/-! ### The difference of the two chains -/

/-- The correction of the speed. -/
noncomputable def qv (h : ℝ) (e : Dir E) (v : E) : E := (ta h * rd E - ‖v‖) • (dir e v : E)

/-- Squared error of the scaled speed. -/
noncomputable def Dq (h : ℝ) (v : E) : ℝ := (‖v‖ / ta h - rd E) ^ 2

theorem refr_eq (h c s : ℝ) (e : Dir E) (v ξ : E) : refr h c s e v ξ = c • (v + qv h e v) + (ta h * s) • ξ := by
  have h1 := SphereMoments.norm_smul_dir e v
  have : v + qv h e v = (ta h * rd E) • (dir e v : E) := by
    nth_rewrite 1 [← h1]; unfold qv; module
  rw [this, refr]; module

theorem kstep_diff (h c : ℝ) (P R : E →L[ℝ] E) (x X a b n g : E) :
    kstep h (fun _ => P) (fun _ => R) (x, c • a + n) g - kstep h (fun _ => P) (fun _ => R) (X, c • b + n) g =
      T h c P (x - X, a - b) := by
  ext
  · rw [Prod.fst_sub, kstep_fst, kstep_fst, T_apply, Tv_apply]
    simp only [map_add, map_sub, map_smul]; module
  · rw [Prod.snd_sub, kstep_snd, kstep_snd, T_apply, Tv_apply]
    simp only [map_add, map_sub, map_smul]; module

/-- **The difference after one step.** -/
theorem diff (h c s : ℝ) (P R : E →L[ℝ] E) (e : Dir E) (p : (E × E) × (E × E)) (ω : E × E) :
    (both (Pc h c s P R e) (Pg h c s P R) (p, ω)).1 - (both (Pc h c s P R e) (Pg h c s P R) (p, ω)).2 =
      T h c P (p.1 - p.2 + (0, qv h e p.1.2)) := by
  have e1 : (both (Pc h c s P R e) (Pg h c s P R) (p, ω)).1 =
      kstep h (fun _ => P) (fun _ => R) (p.1.1, c • (p.1.2 + qv h e p.1.2) + (ta h * s) • ω.1) ω.2 := by
    rw [← refr_eq]; rfl
  have e2 : (both (Pc h c s P R e) (Pg h c s P R) (p, ω)).2 =
      kstep h (fun _ => P) (fun _ => R) (p.2.1, c • p.2.2 + (ta h * s) • ω.1) ω.2 := rfl
  rw [e1, e2, kstep_diff]
  congr 1
  ext <;> simp; abel

theorem nq_qv (h0 : 0 < h) (h2 : h < 2) (e : Dir E) (v : E) : nq h ((0 : E), qv h e v) = Dq h v := by
  obtain ⟨t0, t2, m0⟩ := ta_facts h0 h2
  have hu : ‖(dir e v : E)‖ = 1 := by simpa using (dir e v).2
  unfold nq qv Dq
  rw [norm_zero, norm_smul, hu, mul_one, norm_eq_abs, sq_abs]
  have e1 : ‖v‖ = ta h * (‖v‖ / ta h) := by field_simp
  nth_rewrite 1 [e1]
  calc _ = ta h ^ 2 * (1 - h ^ 2 / 4) * (rd E - ‖v‖ / ta h) ^ 2 := by ring
    _ = _ := by rw [t2]; ring

/-- One coupled step for the contracting quadratic form. -/
theorem V_drift (A : Con h c s ζ Z P R) : ∃ ρ B : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ B ∧ ρ = (1 + √(th h s ζ)) / 2 ∧
    B = (1 + 2 / (1 - √(th h s ζ))) * (1 + (√(th h s ζ))⁻¹) ∧
    ∀ (e : Dir E) (p : (E × E) × (E × E)) (ω : E × E),
      V h c s ζ P ((both (Pc h c s P R e) (Pg h c s P R) (p, ω)).1 - (both (Pc h c s P R e) (Pg h c s P R) (p, ω)).2) ≤
        ρ * V h c s ζ P (p.1 - p.2) + B * Dq h p.1.2 := by
  obtain ⟨t0, t1⟩ := th_facts A.h0 A.h2 A.s0 A.cs A.z0
  obtain ⟨r, hr⟩ : ∃ r, r = √(th h s ζ) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr t0
  have r1 : r < 1 := by rw [hr]; exact (sqrt_lt' one_pos).mpr (by simpa using t1)
  have r1' : 0 < 1 - r := by linarith
  refine ⟨(1 + r) / 2, (1 + 2 / (1 - r)) * (1 + r⁻¹), by positivity, by linarith, by positivity, by rw [hr], by rw [hr], ?_⟩
  intro e p ω
  rw [diff]
  have a1 := V_step A.D A.h0 A.h2 A.c0 A.s0 A.cs A.z0 A.z (p.1 - p.2 + (0, qv h e p.1.2))
  have a2 := V_add_le (c := c) (P := P) (s := s) (ζ := ζ) A.h0 A.h2 (by positivity : 0 < (1 - r) / 2)
      (p.1 - p.2) (0, qv h e p.1.2)
  have a3 := (V_bounds (c := c) (ζ := ζ) A.D A.h0 A.h2 A.s0 A.cs ((0 : E), qv h e p.1.2)).2
  rw [nq_qv A.h0 A.h2] at a3
  rw [← hr] at a1 a3
  have v0 : 0 ≤ V h c s ζ P (p.1 - p.2) := (nq_nonneg (ta_facts A.h0 A.h2).2.2.le _).trans (V_bounds A.D A.h0 A.h2 A.s0 A.cs _).1
  have D0 : 0 ≤ Dq h p.1.2 := by unfold Dq; positivity
  have e1 : 1 + 1 / ((1 - r) / 2) = 1 + 2 / (1 - r) := by field_simp
  rw [e1] at a2
  have b1 : 0 ≤ 1 + 2 / (1 - r) := by positivity
  have b2 := mul_le_mul_of_nonneg_left a3 b1
  have b3 := mul_le_mul_of_nonneg_left (a2.trans (add_le_add_right b2 _)) r0.le
  have b4 : r * ((1 + (1 - r) / 2) * V h c s ζ P (p.1 - p.2)) ≤ (1 + r) / 2 * V h c s ζ P (p.1 - p.2) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) v0
  have b5 : r * ((1 + 2 / (1 - r)) * ((1 + r⁻¹) * Dq h p.1.2)) ≤ (1 + 2 / (1 - r)) * (1 + r⁻¹) * Dq h p.1.2 := by
    have : 0 ≤ (1 + 2 / (1 - r)) * (1 + r⁻¹) * Dq h p.1.2 := by positivity
    nlinarith
  linarith

end RTS.SphereDirectionalPair
