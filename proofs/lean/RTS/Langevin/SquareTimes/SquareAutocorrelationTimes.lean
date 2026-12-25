import RTS.Langevin.SquareTimes.SquareAutocorrelationLimits
import RTS.Langevin.SquareTimes.TwoStepCommonPartRefresh
import RTS.Langevin.CoordinateTimes.AutocorrelationTime

/-!
# The autocorrelation times of `x₁²` and `|x|²` (paper: `thm:observable-times`)

For the chain of `thm:concentration` on `N(0, I_D)` at a small fixed step, with noise friction `γₙ > 0` and refresh friction `γᵣ ≥ 0`:

* `Erg`: the observable `y = ((√D X·u√D, √D e·u), (√D(|X|²-R)/2, √D X·e))` forgets the start at a geometric rate, with constants free of `D`;
* `Times`: the autocorrelations of `(x·e)²` and of `|x|²/D` decay at a geometric rate free of `D`, and their integrated autocorrelation
  times tend to those of the limit linear chains as `D → ∞`, uniformly over all stationary laws and directions `e`;
* `observable_costs`: `B · iat` tends to `(1+γ²)/(2γγₙ) σ₁²` for `(x·e)²` and to `γ/(2γₙ) σ₁²` for `|x|²`, `γ = γₙ + γᵣ`, for `D → ∞` and
  then `h → 0`; `largest_cost` is the maximum with the cost of a coordinate, for the chain without refresh.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsMain

open Sampler NoisyStep StepMoments StepDrift Existence CoordPath CoordNoisy LangevinLimit IatPath IatNear IatLag ObsState ObsErg ObsTimes
  ObsLim ObsCommon RadiusOscLaw RadiusRadial
open CoordChain (γ2)
open CoordLangevin (wseq)
open Langevin (corr)

section defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square of the coordinate `x·e` of `x = √D X`. -/
noncomputable def fE (d : ℝ) (e : E) (s : E × Dir E) : ℝ := (d * ⟪e, s.1⟫) ^ 2

/-- `|x|²/D`. -/
noncomputable def fR (_ : ℝ) (_ : E) (s : E × Dir E) : ℝ := ‖s.1‖ ^ 2

/-- A function of the state at time `i`. -/
noncomputable def val (h σ d κ ν : ℝ) (g : E × Dir E → ℝ) (i : ℕ) (p : (E × Dir E) × (ℕ → E × E)) : ℝ :=
  g (run (Φ h σ d κ ν) p.1 p.2 i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Its autocorrelation at lag `k` when the start has the law `μ`. -/
noncomputable def cor (h σ d κ ν : ℝ) (μ : Measure (E × Dir E)) (g : E × Dir E → ℝ) (k : ℕ) : ℝ :=
  corr (μ.prod (seqL (NL E))) (val h σ d κ ν g 0) (val h σ d κ ν g k)

end defs

/-- **Geometric ergodicity** of the observable, with constants that do not depend on the dimension. The weight is a function of the
observable. -/
def Erg (h σ T R : ℝ) (p : ℕ) : Prop :=
  ∃ C θ B D₀ δ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
      ∀ e : E, ‖e‖ = 1 → ∃ V : E × Dir E → ℝ, Measurable V ∧ (∀ s, 1 + ‖yy d R e s‖ ^ p ≤ V s) ∧
        (∀ s s', yy d R e s = yy d R e s' → V s = V s') ∧
        (∀ μ μ' : Measure (E × Dir E), IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stationary h σ d κ ν μ → Stationary h σ d κ ν μ' →
          μ.map (yy d R e) = μ'.map (yy d R e)) ∧
        ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∫⁻ s, ENNReal.ofReal (V s ^ 2) ∂μ ≤ ENNReal.ofReal B ∧
          ∀ f : Y4 → ℝ, Measurable f → (∀ s, |f (yy d R e s)| ≤ V s) → ∀ k s,
            |∫ ω, f (yy d R e (run (Φ h σ d κ ν) s ω k)) ∂seqL (NL E) - ∫ s, f (yy d R e s) ∂μ| ≤ C * θ ^ k * V s

/-- What the theorem says about one observable `g d e` of the state and the autocorrelations `r` of its limit chain: its variance is at
least of the order `1/w d`, its autocorrelations decay geometrically, `K` times the variance of the mean of `K` records is the variance
times the autocorrelation time up to `C/K`, and the autocorrelation time tends to that of the limit chain. -/
def Times (h σ T : ℝ) (g : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], ℝ → E → E × Dir E → ℝ) (w : ℝ → ℝ) (r : ℕ → ℝ) :
    Prop :=
  ∃ C θ D₀ δ c : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ 0 < c ∧ (∀ k, |r k| ≤ C * θ ^ k) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 →
          c ≤ w d * Var[val h σ d κ ν (g E d e) 0; μ.prod (seqL (NL E))] ∧ cor h σ d κ ν μ (g E d e) 0 = 1 ∧
          (∀ k, |cor h σ d κ ν μ (g E d e) k| ≤ C * θ ^ k) ∧ ∀ K : ℕ, K ≠ 0 →
            |K * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, val h σ d κ ν (g E d e) i p; μ.prod (seqL (NL E))] /
              Var[val h σ d κ ν (g E d e) 0; μ.prod (seqL (NL E))] - iat (cor h σ d κ ν μ (g E d e))| ≤ C / K) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D₁ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₁ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ₁ →
        ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 →
          |iat (cor h σ d κ ν μ (g E d e)) - iat r| ≤ ε

/-- Variances and correlations of affine functions. -/
theorem affine {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X Y : ℕ → Ξ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ i p, X i p = a * Y i p + b) (mX : ∀ i, MemLp (X i) 2 Q) :
    (∀ k, corr Q (Y 0) (Y k) = corr Q (X 0) (X k)) ∧ Var[X 0; Q] = a ^ 2 * Var[Y 0; Q] ∧ ∀ K : ℕ, K ≠ 0 →
      Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, X i p; Q] = a ^ 2 * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, Y i p; Q] := by
  have e : ∀ i, X i = fun p => a * Y i p + b := fun i => funext (h i)
  have mY : ∀ i, MemLp (Y i) 2 Q := fun i => by
    have : Y i = fun p => a⁻¹ * (X i p - b) := funext fun p => by rw [h, add_sub_cancel_right, inv_mul_cancel_left₀ ha.ne']
    rw [this]
    exact ((mX i).sub (memLp_const b)).const_mul a⁻¹
  have v : ∀ Z : Ξ → ℝ, MemLp Z 2 Q → Var[fun p => a * Z p + b; Q] = a ^ 2 * Var[Z; Q] := fun Z mZ => by
    rw [variance_add_const (mZ.const_mul a).aestronglyMeasurable, variance_const_mul]
  refine ⟨fun k => ?_, by rw [e 0, v _ (mY 0)], fun K hK => ?_⟩
  · rw [e 0, e k, RadiusFluct.corr_affine ((mY 0).integrable one_le_two) ((mY k).integrable one_le_two) ha b]
  · have s : (fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, X i p) = fun p => a * ((K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, Y i p) + b :=
      funext fun p => by
        have K0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
        simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    rw [s, v]
    exact (memLp_finsetSum _ fun i _ => mY i).const_mul _

/-- From a function of the observable `y` to a function of the state. -/
theorem times_of {h σ T R : ℝ} (S : Setup h σ T R) (HC : Common h σ T R) {φ : Y4 → ℝ} (mφ : Measurable φ) (hφ : ∀ y, |φ y| ≤ 1 + ‖y‖ ^ 2)
    {r : ℕ → ℝ} {V : ℝ} (V0 : 0 < V)
    (H : ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i),
        Sq h σ T E d κ ν μ e → ∀ k, Tendsto (fun i => ac h σ R (d i) (κ i) (ν i) φ (μ i) (e i) k) atTop (𝓝 (r k)) ∧
          Tendsto (fun i => Var[ob h σ R (d i) (κ i) (ν i) φ (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop (𝓝 V))
    {g : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], ℝ → E → E × Dir E → ℝ} {a b : ℝ → ℝ} (ha : ∀ d, 0 < d → 0 < a d)
    (hg : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℝ) (e : E) (s : E × Dir E),
      φ (yy d R e s) = a d * g E d e s + b d) : Times h σ T g (fun d => a d ^ 2) r := by
  obtain ⟨C, θ, D₀, δ, C0, θ0, θ1, δ0, Hr, H1, H2⟩ := times S HC mφ hφ V0 H
  have key : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 →
          cor h σ d κ ν μ (g E d e) = ac h σ R d κ ν φ μ e ∧
          Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] = a d ^ 2 * Var[val h σ d κ ν (g E d e) 0; μ.prod (seqL (NL E))] ∧
          ∀ K : ℕ, K ≠ 0 → Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, ob h σ R d κ ν φ e i p; μ.prod (seqL (NL E))] =
            a d ^ 2 * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, val h σ d κ ν (g E d e) i p; μ.prod (seqL (NL E))] := by
    intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he
    obtain ⟨-, -, mem, -, -⟩ := H1 E d κ ν P hd hν μ pμ hμ e he
    obtain ⟨a1, a2, a3⟩ := affine (Q := μ.prod (seqL (NL E))) (X := ob h σ R d κ ν φ e) (Y := val h σ d κ ν (g E d e)) (a := a d) (b := b d)
      (ha d (by linarith [P.d4])) (fun i p => hg E d e _) mem
    exact ⟨funext a1, a2, a3⟩
  refine ⟨C, θ, D₀, δ, V / 2, C0, θ0, θ1, δ0, half_pos V0, Hr, ?_, fun ε hε => ?_⟩
  · intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he
    obtain ⟨k1, k2, k3⟩ := key E d κ ν P hd hν μ pμ hμ e he
    obtain ⟨c1, c2, -, c3, c4⟩ := H1 E d κ ν P hd hν μ pμ hμ e he
    have a0 : a d ^ 2 ≠ 0 := (pow_pos (ha d (by linarith [P.d4])) 2).ne'
    rw [k1]
    refine ⟨by rw [← k2]; exact c1, c2, c3, fun K hK => ?_⟩
    have := c4 K hK
    rw [k2, k3 K hK, mul_left_comm, mul_div_mul_left _ _ a0] at this
    exact this
  · obtain ⟨D₁, δ₁, δ10, K⟩ := H2 ε hε
    refine ⟨max D₀ D₁, min δ δ₁, lt_min δ0 δ10, ?_⟩
    intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he
    rw [(key E d κ ν P ((le_max_left _ _).trans hd) (hν.trans (min_le_left _ _)) μ pμ hμ e he).1]
    exact K E d κ ν P ((le_max_right _ _).trans hd) (hν.trans (min_le_right _ _)) μ pμ hμ e he

theorem erg_of {h σ T R : ℝ} (S : Setup h σ T R) (HC : Common h σ T R) {p : ℕ} (hp : p ≠ 0) : Erg h σ T R p := by
  obtain ⟨C, θ, B, D₀, δ, C0, θ0, θ1, B0, δ0, H⟩ := geometric S HC hp
  refine ⟨C, θ, 4 * B, D₀, δ, C0, θ0, θ1, δ0, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν e he
  obtain ⟨V, mV, V1, Vp, Vy, Hl, K⟩ := H E d κ ν P hd hν e he
  refine ⟨fun s => 2 * V s, mV.const_mul 2, fun s => by linarith [V1 s, Vp s],
    fun s s' hs => congrArg (2 * ·) (Vy s s' hs), Hl, fun μ pμ hμ => ?_⟩
  obtain ⟨k1, k2⟩ := K μ pμ hμ
  refine ⟨?_, fun f mf hf k s => ?_⟩
  · have e4 : ∀ s, ENNReal.ofReal ((2 * V s) ^ 2) = ENNReal.ofReal 4 * ENNReal.ofReal (V s ^ 2) := fun s => by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    simp only [e4]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num)]
    gcongr
  · have := k2 (fun y => 2⁻¹ * f y) (mf.const_mul _) (fun s => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith [hf s]) k s
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at this
    linarith

variable {γn γr : ℝ}

/-- **`thm:observable-times`(i), (ii).** -/
theorem observable_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ 0 ≤ C₀ ∧
    ∀ h σ T, Scaled γn γr h σ T → h ≤ h₀ → Setup h σ T (Rs h) ∧ |Rs h - 1| ≤ C₀ * h ∧
      (∀ R', 0 ≤ R' → Fl h σ T (R', 0) = (R', 0) → R' = Rs h) ∧
      -- (i)
      (∀ p : ℕ, p ≠ 0 → Erg h σ T (Rs h) p) ∧
      -- (ii)
      Times h σ T (fun E _ _ => fE (E := E)) (fun _ => 1) (acf (seqL γ2) wseq h σ T (Rs h) fun x => x ^ 2) ∧
      ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0 ∧
        Times h σ T (fun E _ _ => fR (E := E)) (fun d => d ^ 2) (RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ)) := by
  obtain ⟨h1, C₀, Rs, h10, C00, H⟩ := seq_limits hγ hr
  obtain ⟨h2, h20, Hc⟩ := ObsStrict.cb_ne (γr := γr) hγ C₀
  refine ⟨min h1 h2, C₀, Rs, lt_min h10 h20, C00, fun h σ T S hh => ?_⟩
  obtain ⟨SR, hR, uni, r, b, st, pos, L⟩ := H h σ T S (hh.trans (min_le_left _ _))
  have HC : Common h σ T (Rs h) := common_all SR (Hc h σ T (Rs h) S (hh.trans (min_le_right _ _)) SR.hR hR)
  obtain ⟨V₁, V₂, V10, V20, K⟩ := L HC
  refine ⟨SR, hR, uni, fun p hp => erg_of SR HC hp, ?_, r, b, st, pos, ?_⟩
  · have := times_of SR HC sq_e_meas sq_e_le V10 (fun E _ _ _ _ _ d κ ν μ e s k => (K E d κ ν μ e s k).1)
      (g := fun E _ _ => fE (E := E)) (a := fun _ => 1) (b := fun _ => 0) (fun _ _ => one_pos) (fun E _ _ d e s => by
        rw [one_mul, add_zero]; rfl)
    simpa only [one_pow] using this
  · exact times_of SR HC sq_r_meas sq_r_le V20 (fun E _ _ _ _ _ d κ ν μ e s k => (K E d κ ν μ e s k).2)
      (g := fun E _ _ => fR (E := E)) (a := fun d => d) (b := fun d => -(d * Rs h)) (fun _ hd => hd) (fun E _ _ d e s => by
        change 2 * (d * (‖s.1‖ ^ 2 - Rs h) / 2) = d * ‖s.1‖ ^ 2 + -(d * Rs h); ring)

end RTS.ObsMain
