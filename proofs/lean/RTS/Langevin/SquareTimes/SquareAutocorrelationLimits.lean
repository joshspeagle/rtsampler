import RTS.Langevin.SquareTimes.ObservableAutocorrelationTimes
import RTS.Langevin.RadialOscillator.RadialLangevinLimit
import RTS.Langevin.GaussianLangevin.LangevinLimitWhole

/-!
# The limits of the autocorrelations of `x₁²` and `|x|²` (paper: `thm:observable-times`(ii))

`sq_e` and `sq_r` are the two functions of the observable, `(x·e)²` and `(|x|² - D R)/√D`. Along every sequence of stationary chains with
`D → ∞` at a fixed step the autocorrelation of `(x·e)²` at lag `k` tends to that of the square of the first component of the limit linear
chain of `thm:limit`, and the autocorrelation of `|x|²` to that of the first component of the limit chain of `res:radial`(i).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsLim

open Sampler NoisyStep StepMoments StepDrift LimitLinear CoordPath CoordNoisy IatNear IatLag LangevinLimit RadiusCorr ObsState ObsErg ObsTimes
  RadiusOscLaw RadiusLinPath RadiusOscDim RadiusRadial
open RadiusOsc (zR zR_meas)
open RadiusProcess (G G_meas)
open CoordChain (nx γ2)
open CoordLangevin (wseq)
open Langevin (corr)

/-- `(x·e)²`. -/
def sq_e (y : Y4) : ℝ := y.2.2 ^ 2

/-- `(|x|² - D R)/√D`. -/
def sq_r (y : Y4) : ℝ := 2 * y.2.1

theorem sq_e_meas : Measurable sq_e := by unfold sq_e; fun_prop

theorem sq_r_meas : Measurable sq_r := by unfold sq_r; fun_prop

theorem comp_le (y : Y4) : |y.2.2| ≤ ‖y‖ ∧ |y.2.1| ≤ ‖y‖ :=
  ⟨(norm_snd_le y.2).trans (norm_snd_le y), (norm_fst_le y.2).trans (norm_snd_le y)⟩

theorem sq_e_le (y : Y4) : |sq_e y| ≤ 1 + ‖y‖ ^ 2 := by
  have := pow_le_pow_left₀ (abs_nonneg _) (comp_le y).1 2
  rw [sq_e, abs_pow]; linarith

theorem sq_r_le (y : Y4) : |sq_r y| ≤ 1 + ‖y‖ ^ 2 := by
  have := (comp_le y).2
  rw [sq_r, abs_mul, abs_two]; nlinarith [sq_nonneg (‖y‖ - 1)]

theorem sq_e_four (y : Y4) : sq_e y ^ 4 ≤ 16 * (1 + (‖y‖ ^ 4) ^ 2) := by
  have := pow_le_pow_left₀ (abs_nonneg _) (comp_le y).1 8
  have e : sq_e y ^ 4 = |y.2.2| ^ 8 := by rw [sq_e, ← pow_mul, ← abs_pow, abs_of_nonneg (by positivity)]
  rw [e, ← pow_mul]
  have : 0 ≤ ‖y‖ ^ 8 := by positivity
  norm_num; linarith

theorem sq_r_four (y : Y4) : sq_r y ^ 4 ≤ 16 * (1 + (‖y‖ ^ 4) ^ 2) := by
  have := pow_le_pow_left₀ (abs_nonneg _) (comp_le y).2 4
  have e : sq_r y ^ 4 = 16 * |y.2.1| ^ 4 := by rw [sq_r, mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ y.2.1 ^ 4)]; norm_num
  rw [e]
  nlinarith [sq_nonneg (‖y‖ ^ 4 - 1), sq_nonneg (‖y‖ ^ 4)]

theorem var_ne {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {X : Ξ → ℝ} (h : corr Q X X = 1) : Var[X; Q] ≠ 0 := fun h0 => by
  rw [corr, h0, zero_mul, sqrt_zero, div_zero] at h; exact zero_ne_one h

variable {h σ T R : ℝ}

/-- Weak convergence of the pairs gives the limits of the autocorrelations and of the variance. -/
theorem conv (S : Setup h σ T R) (HC : Common h σ T R) {φ : Y4 → ℝ}
    (mφ : Measurable φ) (hφ : ∀ y, |φ y| ≤ 1 + ‖y‖ ^ 2) (hφ4 : ∀ y, φ y ^ 4 ≤ 16 * (1 + (‖y‖ ^ 4) ^ 2)) {Ξ₀ : Type*} [MeasurableSpace Ξ₀]
    {Q₀ : Measure Ξ₀} [IsProbabilityMeasure Q₀] {X₀ : ℕ → Ξ₀ → ℝ} (mX₀ : ∀ k, Measurable (X₀ k)) (v : Var[X₀ 0; Q₀] ≠ 0)
    {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ} {μ : ∀ i, Measure (E i × Dir (E i))} [∀ i, IsProbabilityMeasure (μ i)]
    {e : ∀ i, E i} (s : Sq h σ T E d κ ν μ e) (k : ℕ)
    (H : Tendsto (fun i => pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) φ (e i) 0)
      (ob h σ R (d i) (κ i) (ν i) φ (e i) k)) atTop (𝓝 (pairL Q₀ (X₀ 0) (X₀ k)))) :
    Tendsto (fun i => ac h σ R (d i) (κ i) (ν i) φ (μ i) (e i) k) atTop (𝓝 (corr Q₀ (X₀ 0) (X₀ k))) ∧
      Tendsto (fun i => Var[ob h σ R (d i) (κ i) (ν i) φ (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop (𝓝 Var[X₀ 0; Q₀]) := by
  obtain ⟨C, θ, B, D₁, δ₁, _, _, _, B0, δ10, H1⟩ := covariances S HC (p := 4) (by norm_num)
  have ev := s.ev D₁ δ10
  have mom : ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (φ (yy (d i) R (e i) s) ^ 4) ∂μ i ≤ ENNReal.ofReal (16 * (1 + B)) := ev.mono fun i hi => by
    have m := (H1 (E i) (d i) (κ i) (ν i) (s.par i) hi.1 hi.2 (e i) (s.unit i) (μ i) inferInstance (s.stat i)).1
    have pt : ∀ x : E i × Dir (E i), ENNReal.ofReal (φ (yy (d i) R (e i) x) ^ 4) ≤
        ENNReal.ofReal 16 * (1 + ENNReal.ofReal ((‖yy (d i) R (e i) x‖ ^ 4) ^ 2)) := fun x => by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hφ4 _)
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one B0, ENNReal.ofReal_one]
    gcongr
  have q : Measurable fun y : ℝ => ENNReal.ofReal (y ^ 4) := by fun_prop
  have m2 : ∀ᶠ i in atTop, ∃ B, ∫⁻ s, ENNReal.ofReal (φ (yy (d i) R (e i) s) ^ 2) ∂μ i ≤ ENNReal.ofReal B := mom.mono fun i hi => by
    refine ⟨1 + 16 * (1 + B), ?_⟩
    have pt : ∀ x : E i × Dir (E i), ENNReal.ofReal (φ (yy (d i) R (e i) x) ^ 2) ≤
        1 + ENNReal.ofReal (φ (yy (d i) R (e i) x) ^ 4) := fun x => by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (φ (yy (d i) R (e i) x) ^ 2 - 1), sq_nonneg (φ (yy (d i) R (e i) x))]
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one]
    gcongr
  exact limits (fun i => ob_meas mφ 0) (fun i => ob_meas mφ k) (mX₀ 0) (mX₀ k) H (by positivity : 0 ≤ 16 * (1 + B))
    (mom.mono fun i hi => (ob_lint mφ (s.stat i) q 0).trans_le hi) (mom.mono fun i hi => (ob_lint mφ (s.stat i) q k).trans_le hi)
    (m2.mono fun i ⟨B, hB⟩ => (ob_var mφ (s.stat i) hB k).symm) v

section seq

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ} {μ : ∀ i, Measure (E i × Dir (E i))} {e : ∀ i, E i}

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- **A continuous function of `x·e` at two times.** -/
theorem pair_e {f : ℝ → ℝ} (hf : Continuous f) {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ R, 0 < R →
    Fl h σ T (R, 0) = (R, 0) →
    ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
      [∀ i, IsProbabilityMeasure (μ i)] (e : ∀ i, E i), Sq h σ T E d κ ν μ e → ∀ k : ℕ,
        Tendsto (fun i => pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) (fun y => f y.2.2) (e i) 0)
          (ob h σ R (d i) (κ i) (ν i) (fun y => f y.2.2) (e i) k)) atTop
          (𝓝 (pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2))
            (fun p => f (LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0))
            fun p => f (LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0))) := by
  obtain ⟨h0, h00, H⟩ := coordinates hγ hr
  refine ⟨h0, h00, fun h σ T S hh R R0 fix E _ _ _ _ _ d κ ν μ _ e s k => ?_⟩
  have orth : ∀ i, Orthonormal ℝ fun _ : Fin 1 => e i := fun i => ⟨fun _ => s.unit i, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have t := H h σ T S hh R R0 fix 1 E d κ ν (fun i => 1) μ ⟨s.prob, s.par, fun i => CoordNoise.nrm_one, s.dim, s.refr, s.stat⟩ 1
    (fun i _ => e i) (fun i _ => e i) orth orth (fun _ _ => 1) (fun _ => 1) (fun i j => by simp [ContinuousLinearMap.one_def])
    (fun j => tendsto_const_nhds) (fun _ => LinearLaw.block ℝ (root R)) (fun _ => (LimitWhole.stationary_iff S R0 fix _).mpr rfl) 2 ![0, k]
  let g' : (Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => (f (x 0 0), f (x 1 0))
  have cg' : Continuous g' := by fun_prop
  let g : (Fin 1 → Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => g' (x 0)
  have cg : Continuous g := by fun_prop
  have t' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t cg
  have mr : ∀ i, Measurable fun (p : (E i × Dir (E i)) × (ℕ → E i × E i)) (_ : Fin 1) (q : Fin 2) =>
      CoordStep.co (d i) (e i) (run (Φ h σ (d i) (κ i) (ν i)) p.1 p.2 (![0, k] q)) := fun i =>
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun q => CoordMoment.measurable_co.comp (measurable_run measurable_Φ _)
  have e0 : ∀ i, (jointAt (CoordDrift.stepK h σ (d i) (κ i) (ν i) 1) (fun _ : Fin 1 => CoordStep.co (d i) (e i)) (NL (E i)) (μ i) ![0, k]).map g =
      pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) (fun y => f y.2.2) (e i) 0) (ob h σ R (d i) (κ i) (ν i) (fun y => f y.2.2) (e i) k) := fun i =>
    ProbabilityMeasure.toMeasure_injective (Measure.map_map cg.measurable (mr i))
  have mn : Measurable fun (p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ)) (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q) :=
    measurable_pi_iff.mpr fun q => measurable_run CoordChain.measurable_nx _
  have e1 : (ProbabilityMeasure.pi fun _ : Fin 1 => lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k]).map g =
      pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2)) (fun p => f (LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0))
        fun p => f (LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0) := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change (Measure.pi fun _ : Fin 1 => (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] :
      Measure (Fin 2 → Fin 2 → ℝ))).map (g' ∘ Function.eval 0) = _
    rw [← Measure.map_map cg'.measurable (measurable_pi_apply 0), (measurePreserving_eval (fun _ : Fin 1 =>
      (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] : Measure (Fin 2 → Fin 2 → ℝ))) 0).map_eq]
    change (((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map fun p (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q)).map g' =
      ((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map _
    rw [Measure.map_map cg'.measurable mn]
    congr 1
    funext p
    simp only [Function.comp_apply, g', CoordLangevin.run_lin]
    rfl
  rw [e1] at t'
  exact t'.congr e0

/-- **`|x|²` at two times**, for sequences with the bounds of the concentration theorem. -/
theorem pair_dim (c : HDim h σ T R E d κ ν μ) (hA : ∀ i j, Tendsto (fun k => (JJ h σ T R ^ k) i j) atTop (𝓝 0)) {r : ℕ}
    {b : Matrix (Fin 2) (Fin r) ℝ} (st : St h σ T R b) (n : ℕ) :
    Tendsto (fun i => pairL ((μ i).prod (seqL (NL (E i)))) (fun p => zR (d i) R p.1) fun p => zR (d i) R
      (run (Φ h σ (d i) (κ i) (ν i)) p.1 p.2 n)) atTop
      (𝓝 (pairL ((gk b).prod (seqL (gk (NN h σ T R)))) (fun p => p.1 0) fun p => run (G (opL (JJ h σ T R))) p.1 p.2 n 0)) := by
  have hΦ : ∀ i, Measurable fun p : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) p.1 p.2 := fun i => measurable_step
  have cg : Continuous fun z : Fin (n + 1) → F2 => (z 0 0, z (Fin.last n) 0) := by fun_prop
  have k := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (c.path (m := fun _ => R) (by simp) hA st n) cg
  rw [fdd_two (G_meas (opL (JJ h σ T R))) measurable_id n cg] at k
  exact k.congr fun i => fdd_two (hΦ i) (zz_meas _ _) n cg

end seq

/-- The parameters of `thm:concentration` are those of the radial limit. -/
theorem adm_of {γn γr : ℝ} (S : Scaled γn γr h σ T) : Adm γn γr h σ T := ⟨S.h0, S.hσ, S.noise, S.hT, S.refresh⟩

/-- **The limits along sequences.** For small steps there is one radius `Rs h` with which all statements on the chain hold: the setup, the
stationary law of the limit chain of the radius, and the limits of the autocorrelations of `(x·e)²` and `|x|²` at every fixed lag. -/
theorem seq_limits {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ (h0 C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h0 ∧ 0 ≤ C₀ ∧
    ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → Setup h σ T (Rs h) ∧ |Rs h - 1| ≤ C₀ * h ∧
      (∀ R', 0 ≤ R' → Fl h σ T (R', 0) = (R', 0) → R' = Rs h) ∧
      ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0 ∧
        (Common h σ T (Rs h) → ∃ V₁ V₂ : ℝ, 0 < V₁ ∧ 0 < V₂ ∧
          ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
            [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i),
            Sq h σ T E d κ ν μ e → ∀ k,
              (Tendsto (fun i => ac h σ (Rs h) (d i) (κ i) (ν i) sq_e (μ i) (e i) k) atTop
                  (𝓝 (acf (seqL γ2) wseq h σ T (Rs h) (fun x => x ^ 2) k)) ∧
                Tendsto (fun i => Var[ob h σ (Rs h) (d i) (κ i) (ν i) sq_e (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop (𝓝 V₁)) ∧
              Tendsto (fun i => ac h σ (Rs h) (d i) (κ i) (ν i) sq_r (μ i) (e i) k) atTop (𝓝 (RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ) k)) ∧
                Tendsto (fun i => Var[ob h σ (Rs h) (d i) (κ i) (ν i) sq_r (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop (𝓝 V₂)) := by
  obtain ⟨h1, h10, C₀, C₀0, HS⟩ := setup hγ hr
  obtain ⟨h2, C₁, Rs, h20, HR, HC⟩ := core hγ hr
  obtain ⟨h3, h30, h32, HF⟩ := fixed_ok (by linarith : 0 < γn + γr) h20 HR
  obtain ⟨h4, h40, HU⟩ := orbit_unique hγ hr
  obtain ⟨h5, h50, HP⟩ := pair_e (continuous_pow 2) hγ hr
  refine ⟨min h1 (min h3 (min h4 h5)), C₀, Rs, by positivity, C₀0, fun h σ T S hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨hh1, hh3, hh4, hh5⟩ := hh
  have hh2 := hh3.trans h32
  obtain ⟨R, SR, R1⟩ := HS h σ T S hh1
  -- the two radii agree
  have eR : R = Rs h := by
    obtain ⟨N, ν, μ, pμ, sq, -⟩ := exists_chains S.h0 S.hσ S.hT
    obtain ⟨N', c⟩ := HC h σ T (adm_of S) hh2 _ ν μ sq
    exact HU h σ T S hh4 _ _ SR.hR.le c.R0.le SR.fix c.fix
  subst eR
  obtain ⟨hJ, r, b, st, hS⟩ := HF h σ T (adm_of S) hh3
  refine ⟨SR, R1, fun R' h1 h2 => HU h σ T S hh4 _ _ h1 SR.hR.le h2 SR.fix, r, b, st, hS, fun CM => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) → ℝ, X = fun k p =>
    LinChain.run (M h σ T (Rs h)) (N h σ T (Rs h) 1) wseq p.1 p.2 k 0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → F2 × (ℕ → F2) → ℝ, Y = fun k p => run (G (opL (JJ h σ T (Rs h)))) p.1 p.2 k 0 := ⟨_, rfl⟩
  have mX : ∀ k, Measurable (X k) := fun k => by
    rw [hX]; simp only [CoordLangevin.run_lin]
    exact ((measurable_pi_apply 0).comp (measurable_run CoordChain.measurable_nx k)).pow_const 2
  have mz : Measurable fun z : F2 => z 0 := by fun_prop
  have mY : ∀ k, Measurable (Y k) := fun k => by rw [hY]; exact mz.comp (measurable_run (G_meas _) k)
  have cX : ∀ k, corr ((LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)) (X 0) (X k) =
      acf (seqL γ2) wseq h σ T (Rs h) (fun x => x ^ 2) k := fun k => by rw [hX]; rfl
  have cY : ∀ k, corr ((gk b).prod (seqL (gk (NN h σ T (Rs h))))) (Y 0) (Y k) = RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ) k := fun k => by
    rw [hY]; exact corr_lin st hS k
  have x1 : Var[X 0; (LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)] ≠ 0 := var_ne (by
    have rs := root_sq SR.hR
    have st := LimitLinear.stationary SR.h0 SR.hR SR.hσ SR.hT SR.fix
    rw [← rs] at st
    rw [hX, (LinChainCorr.corr_chain CoordLangevin.noise_seq SR.hR zero_le_one rs st 0).2]; simp)
  have y1 : Var[Y 0; (gk b).prod (seqL (gk (NN h σ T (Rs h))))] ≠ 0 := var_ne (by
    rw [cY, RadiusLinPath.rho, pow_zero, one_mul, div_self hS.ne'])
  refine ⟨_, _, lt_of_le_of_ne (variance_nonneg _ _) x1.symm, lt_of_le_of_ne (variance_nonneg _ _) y1.symm, ?_⟩
  intro E _ _ _ _ _ d κ ν μ e s k
  haveI := s.prob
  constructor
  · rw [← cX]
    refine conv SR CM sq_e_meas sq_e_le sq_e_four mX x1 s k ?_
    rw [hX]
    exact HP h σ T S hh5 (Rs h) SR.hR SR.fix E d κ ν μ e s k
  · rw [← cY]
    refine conv SR CM sq_r_meas sq_r_le sq_r_four mY y1 s k ?_
    have fin : ∀ i, ((Module.finrank ℝ (E i) : ℕ) : ℝ) = d i ^ 2 := fun i => (s.par i).hD.symm
    have de : ∀ i, d i = dm (E i) := fun i => by rw [dm, fin, sqrt_sq (s.par i).hd]
    have ke : ∀ i, κ i = kp (E i) := fun i => by rw [kp, fin, (s.par i).hκ]
    have sq : NfxConc.Seq h σ T E ν μ := by
      refine ⟨?_, fun i => (s.par i).hν, ?_, .of_forall fun i => ⟨s.prob i, ?_⟩⟩
      · refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
        simp only [fin]
        exact (tendsto_pow_atTop two_ne_zero).comp s.dim
      · simp only [fin]; exact s.refr
      · have := s.stat i
        rw [ke i] at this
        change Stationary h σ (dm (E i)) (kp (E i)) (ν i) (μ i)
        rw [← de i]; exact this
    obtain ⟨N, c⟩ := HC h σ T (adm_of S) hh2 E ν μ sq
    refine (tendsto_add_atTop_iff_nat N).mp ?_
    rw [hY]
    refine (pair_dim c hJ st k).congr fun i => ?_
    rw [← de, ← ke]
    have z : ∀ x : E (i + N) × Dir (E (i + N)), zR (d (i + N)) (Rs h) x = sq_r (yy (d (i + N)) (Rs h) (e (i + N)) x) := fun x => by
      change _ = 2 * (d (i + N) * (‖x.1‖ ^ 2 - Rs h) / 2)
      rw [zR]; ring
    simp only [z]
    rfl

end RTS.ObsLim
