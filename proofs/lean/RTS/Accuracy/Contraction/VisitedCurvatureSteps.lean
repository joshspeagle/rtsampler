import RTS.Accuracy.Contraction.PositionDependentErrors
import RTS.Concentration.Coordinates.MeansFromFixedState
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Curvature at the visited states: the steps of the proof (paper: `prop:visited`)

`kept` bounds the mean of a function of the state on the event that the first `n` steps of the path stay in a set `A` of pairs of
consecutive states. The drift condition is needed only for steps in `A`. `exits` bounds the probability that the path leaves a set of
states. `rest_at` is one step of the chain towards the mode under conditions at the present midpoint alone, and `energy_at` is one step of the
energy for a target whose potential stays below its quadratic model at the present midpoint.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateVisit

open RateForm RateTarget RatePair RateEnergy CoordPath IatPath
open ChainStep (mid)

section path

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]

/-- The first step of the path and the rest. -/
theorem one_step (hΦ : Measurable Φ) (s : S) {H : S × (ℕ → Ω) → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ ω, H (run Φ s ω 1, shift 1 ω) ∂seqL N = ∫⁻ o, ∫⁻ ω, H (Φ (s, o), ω) ∂seqL N ∂N := by
  have mp : Measurable fun ω : ℕ → Ω => (run Φ s ω 1, shift 1 ω) := (measurable_from hΦ s 1).prodMk (measurable_shift 1)
  have p := prob_iter (N := N) (μ := dirac s) hΦ 1
  rw [← lintegral_map mH mp, map_run hΦ s 1, lintegral_prod _ mH.aemeasurable]
  have mi : Measurable fun x => ∫⁻ ω, H (x, ω) ∂seqL N := mH.lintegral_prod_right'
  change ∫⁻ x, (∫⁻ ω, H (x, ω) ∂seqL N) ∂law Φ N (dirac s) = _
  have mc : Measurable fun a : S × Ω => ∫⁻ ω, H (Φ a, ω) ∂seqL N := mi.comp hΦ
  rw [law, lintegral_map mi hΦ, Measure.dirac_prod, lintegral_map mc measurable_prodMk_left]

theorem run_next (s : S) (ω : ℕ → Ω) (k : ℕ) : run Φ s ω (k + 1) = run Φ (run Φ s ω 1) (shift 1 ω) k := by
  rw [add_comm, run_add]; rfl

/-- The first `n` steps of the path from `s` are pairs in `A`. -/
def Kept (Φ : S × Ω → S) (A : Set (S × S)) (n : ℕ) (s : S) : Set (ℕ → Ω) := {ω | ∀ k < n, (run Φ s ω k, run Φ s ω (k + 1)) ∈ A}

theorem meas_kept (hΦ : Measurable Φ) {A : Set (S × S)} (mA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {p : S × (ℕ → Ω) | p.2 ∈ Kept Φ A n p.1} := by
  have : {p : S × (ℕ → Ω) | p.2 ∈ Kept Φ A n p.1} = ⋂ k ∈ Finset.range n, (fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 k, run Φ p.1 p.2 (k + 1))) ⁻¹' A := by
    ext p; simp [Kept]
  rw [this]
  exact Finset.measurableSet_biInter _ fun k _ => ((measurable_run hΦ k).prodMk (measurable_run hΦ (k + 1))) mA

theorem kept_succ (A : Set (S × S)) (n : ℕ) (s : S) (ω : ℕ → Ω) :
    ω ∈ Kept Φ A (n + 1) s ↔ (s, run Φ s ω 1) ∈ A ∧ shift 1 ω ∈ Kept Φ A n (run Φ s ω 1) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [run_next, run_next s ω (k + 1)] at this
  · rintro ⟨h1, h2⟩ k hk
    cases k with
    | zero => exact h1
    | succ k =>
      have := h2 k (by omega)
      rwa [← run_next, ← run_next s ω (k + 1)] at this

open Classical in
/-- **The mean along paths that stay in `A`.** The drift is needed only for the steps in `A`. -/
theorem kept (hΦ : Measurable Φ) {A : Set (S × S)} (mA : MeasurableSet A) {f : S → ℝ≥0∞} (mf : Measurable f) {ρ C : ℝ≥0∞}
    (h : ∀ s, ∫⁻ o, A.indicator (fun p => f p.2) (s, Φ (s, o)) ∂N ≤ ρ * f s + C) (n : ℕ) (s : S) :
    ∫⁻ ω in Kept Φ A n s, f (run Φ s ω n) ∂seqL N ≤ ρ ^ n * f s + C * ∑ k ∈ range n, ρ ^ k := by
  have ms : ∀ n s, MeasurableSet (Kept Φ A n s : Set (ℕ → Ω)) := fun n s => (meas_kept hΦ mA n).preimage measurable_prodMk_left
  induction n generalizing s with
  | zero =>
    have : (Kept Φ A 0 s : Set (ℕ → Ω)) = Set.univ := by ext; simp [Kept]
    rw [this, Measure.restrict_univ]
    change ∫⁻ _, f s ∂seqL N ≤ _
    simp
  | succ n ih =>
    let H : S × (ℕ → Ω) → ℝ≥0∞ := fun p => A.indicator 1 (s, p.1) * {q : S × (ℕ → Ω) | q.2 ∈ Kept Φ A n q.1}.indicator (fun q => f (run Φ q.1 q.2 n)) p
    have mg : Measurable fun q : S × (ℕ → Ω) => f (run Φ q.1 q.2 n) := mf.comp (measurable_run hΦ n)
    have mH : Measurable H := ((measurable_const.indicator mA).comp (measurable_const.prodMk measurable_fst)).mul (mg.indicator (meas_kept hΦ mA n))
    have e : ∀ ω, (Kept Φ A (n + 1) s).indicator (fun ω => f (run Φ s ω (n + 1))) ω = H (run Φ s ω 1, shift 1 ω) := fun ω => by
      by_cases k : ω ∈ Kept Φ A (n + 1) s
      · have k' := (kept_succ A n s ω).mp k
        have k2 : (run Φ s ω 1, shift 1 ω) ∈ {q : S × (ℕ → Ω) | q.2 ∈ Kept Φ A n q.1} := k'.2
        simp only [H]
        rw [Set.indicator_of_mem k, Set.indicator_of_mem k'.1, Set.indicator_of_mem k2, Pi.one_apply, one_mul, run_next]
      · rw [Set.indicator_of_notMem k]
        by_cases k1 : (s, run Φ s ω 1) ∈ A
        · have k2 : (run Φ s ω 1, shift 1 ω) ∉ {q : S × (ℕ → Ω) | q.2 ∈ Kept Φ A n q.1} := fun k2 => k ((kept_succ A n s ω).mpr ⟨k1, k2⟩)
          simp only [H]
          rw [Set.indicator_of_notMem k2, mul_zero]
        · simp only [H]
          rw [Set.indicator_of_notMem k1, zero_mul]
    rw [← lintegral_indicator (ms (n + 1) s), lintegral_congr e, one_step hΦ s mH]
    have i1 : ∀ o, ∫⁻ ω, H (Φ (s, o), ω) ∂seqL N ≤ ρ ^ n * A.indicator (fun p => f p.2) (s, Φ (s, o)) + C * ∑ k ∈ range n, ρ ^ k := fun o => by
      have e2 : ∀ ω, H (Φ (s, o), ω) = A.indicator 1 (s, Φ (s, o)) * (Kept Φ A n (Φ (s, o))).indicator (fun ω => f (run Φ (Φ (s, o)) ω n)) ω := fun ω => rfl
      simp only [e2]
      have m3 : Measurable fun ω => (Kept Φ A n (Φ (s, o))).indicator (fun ω => f (run Φ (Φ (s, o)) ω n)) ω :=
        (mf.comp (measurable_from hΦ _ n)).indicator (ms n _)
      rw [lintegral_const_mul _ m3, lintegral_indicator (ms n _)]
      by_cases k : (s, Φ (s, o)) ∈ A
      · rw [Set.indicator_of_mem k, Set.indicator_of_mem k, Pi.one_apply, one_mul]; exact ih _
      · rw [Set.indicator_of_notMem k, zero_mul]; exact bot_le
    refine (lintegral_mono i1).trans ?_
    have m1 : Measurable fun o => A.indicator (fun p => f p.2) (s, Φ (s, o)) :=
      ((mf.comp measurable_snd).indicator mA).comp (measurable_const.prodMk (hΦ.comp measurable_prodMk_left))
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ m1, lintegral_const, measure_univ, mul_one, sum_range_succ, mul_add]
    calc _ ≤ ρ ^ n * (ρ * f s + C) + C * ∑ k ∈ range n, ρ ^ k := by gcongr; exact h s
      _ = _ := by ring

/-- **The probability of leaving a set of states.** `f` is at least `R` outside of `A` and its mean grows by at most `C` in a step from `A`. -/
theorem exits (hΦ : Measurable Φ) {A : Set S} (mA : MeasurableSet A) {f : S → ℝ≥0∞} (mf : Measurable f) {C R : ℝ≥0∞}
    (h : ∀ s ∈ A, ∫⁻ o, f (Φ (s, o)) ∂N ≤ f s + C) (hR : ∀ s ∉ A, R ≤ f s) (n : ℕ) (s : S) :
    R * seqL N {ω | ∃ k < n, run Φ s ω k ∉ A} ≤ f s + n * C := by
  have me : ∀ n, MeasurableSet {p : S × (ℕ → Ω) | ∃ k < n, run Φ p.1 p.2 k ∉ A} := fun n => by
    have : {p : S × (ℕ → Ω) | ∃ k < n, run Φ p.1 p.2 k ∉ A} = ⋃ k ∈ Finset.range n, (fun p : S × (ℕ → Ω) => run Φ p.1 p.2 k) ⁻¹' Aᶜ := by
      ext p; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ => measurable_run hΦ k mA.compl
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    by_cases k : s ∈ A
    · let H : S × (ℕ → Ω) → ℝ≥0∞ := {q : S × (ℕ → Ω) | ∃ k < n, run Φ q.1 q.2 k ∉ A}.indicator 1
      have mH : Measurable H := measurable_const.indicator (me n)
      have e : ∀ ω, {ω | ∃ k < n + 1, run Φ s ω k ∉ A}.indicator (1 : (ℕ → Ω) → ℝ≥0∞) ω = H (run Φ s ω 1, shift 1 ω) := fun ω => by
        have : ω ∈ {ω | ∃ k < n + 1, run Φ s ω k ∉ A} ↔ (run Φ s ω 1, shift 1 ω) ∈ {q : S × (ℕ → Ω) | ∃ k < n, run Φ q.1 q.2 k ∉ A} := by
          constructor
          · rintro ⟨j, hj, h⟩
            cases j with
            | zero => exact absurd k h
            | succ j => exact ⟨j, by omega, by rwa [run_next] at h⟩
          · rintro ⟨j, hj, h⟩
            exact ⟨j + 1, by omega, by rw [run_next]; exact h⟩
        by_cases w : ω ∈ {ω | ∃ k < n + 1, run Φ s ω k ∉ A}
        · rw [Set.indicator_of_mem w]; exact (Set.indicator_of_mem (this.mp w) (1 : S × (ℕ → Ω) → ℝ≥0∞)).symm
        · rw [Set.indicator_of_notMem w]; exact (Set.indicator_of_notMem (fun x => w (this.mpr x)) (1 : S × (ℕ → Ω) → ℝ≥0∞)).symm
      have m0 : MeasurableSet {ω : ℕ → Ω | ∃ k < n + 1, run Φ s ω k ∉ A} := (me (n + 1)).preimage measurable_prodMk_left
      rw [← lintegral_indicator_one m0, lintegral_congr e, one_step hΦ s mH]
      have m1 : Measurable fun o => ∫⁻ ω, H (Φ (s, o), ω) ∂seqL N :=
        (mH.lintegral_prod_right' : Measurable fun x => ∫⁻ ω, H (x, ω) ∂seqL N).comp (hΦ.comp measurable_prodMk_left)
      rw [← lintegral_const_mul _ m1]
      have i1 : ∀ o, R * ∫⁻ ω, H (Φ (s, o), ω) ∂seqL N ≤ f (Φ (s, o)) + n * C := fun o => by
        have e2 : ∀ ω, H (Φ (s, o), ω) = {ω | ∃ k < n, run Φ (Φ (s, o)) ω k ∉ A}.indicator (1 : (ℕ → Ω) → ℝ≥0∞) ω := fun ω => rfl
        simp only [e2]
        have m4 : MeasurableSet {ω : ℕ → Ω | ∃ k < n, run Φ (Φ (s, o)) ω k ∉ A} := (me n).preimage measurable_prodMk_left
        rw [lintegral_indicator_one m4]
        exact ih _
      refine (lintegral_mono i1).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc _ ≤ f s + C + n * C := by gcongr; exact h s k
        _ = _ := by ring
    · calc _ ≤ R * 1 := by gcongr; exact prob_le_one
        _ ≤ f s + 0 := by rw [mul_one, add_zero]; exact hR s k
        _ ≤ _ := by gcongr; exact bot_le

end path

section mode

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] {β : Type*} [Fintype β]
  {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ} {c θ h κ₀ κ₁ m M χ ℓ : ℝ} {p : β → ℝ} {n : β → E → E} {K : β → E → E →L[ℝ] E} {s : E → E}

/-- **One step towards the mode.** Everything is assumed at the present midpoint `y` only. The bounds `lo` and `hi` hold if the mean of
the Hessian over the segment from the mode to `y` has its eigenvalues in `[m, M]`. -/
theorem rest_at (P : Par c θ κ₀ κ₁ κ) (H : Cond c θ h κ₁ m M χ ℓ) (m0 : 0 < m) (mM : m ≤ M) (χ0 : 0 ≤ χ) (p0 : ∀ b, 0 ≤ p b)
    (p1 : ∑ b, p b = 1) {x₀ y : E} {V₀ : ℝ} (V00 : 0 ≤ V₀) (firm : ∀ v, ∑ b, p b * ‖K b y v‖ ^ 2 ≤ ⟪∑ b, p b • K b y v, v⟫)
    (bar : ∀ v, ‖∑ b, p b • K b y v - Kd e κ v‖ ≤ χ * ‖v‖) (mean : ∑ b, p b • n b y = 0)
    (var : ∑ b, p b * ‖n b y‖ ^ 2 ≤ 2 * ℓ ^ 2 * ‖y - x₀‖ ^ 2 + 2 * V₀) (lo : m * ‖y - x₀‖ ^ 2 ≤ -⟪y - x₀, s y⟫)
    (hi : ‖s y‖ ^ 2 ≤ M * -⟪y - x₀, s y⟫) (v : E) :
    ∑ b, p b * MM e κ c θ κ₁ (y - x₀ + θ • vk s n K h b y v) (c • vk s n K h b y v) ≤
      (1 - lam c θ h κ₀ m) * MM e κ c θ κ₁ (y - x₀) v + 72 * (θ ^ 2 / (1 - c * κ₁)) * (h ^ 2 * V₀) := by
  have ex : ∀ b, vk s n K h b y v = K b y v + h • n b y + h • s y := fun b => by simp only [vk]; module
  simp only [ex]
  have mr : ∑ b, p b • (h • n b y) = 0 := by
    have k : ∀ b, p b • (h • n b y) = h • (p b • n b y) := fun b => by module
    simp only [k, ← smul_sum, mean, smul_zero]
  have r2 : ∑ b, p b * ‖h • n b y‖ ^ 2 ≤ 2 * (0 * ‖y - x₀‖) ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * ‖y - x₀‖ ^ 2 + 2 * h ^ 2 * V₀ := by
    have k : ∀ b, p b * ‖h • n b y‖ ^ 2 = h ^ 2 * (p b * ‖n b y‖ ^ 2) := fun b => by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    simp only [k, ← mul_sum]
    have := mul_le_mul_of_nonneg_left var (sq_nonneg h)
    linarith
  have co := core (e := e) (u := fun b => K b y v) (ρ := fun b => h • n b y) (d := y - x₀) (f := v) (a := s y) (Λ := 0) (V := 2 * h ^ 2 * V₀)
    P H m0 mM χ0 p0 p1 (firm v) (bar v) (by rw [mr]; simp) le_rfl r2 (by positivity) lo hi
  refine co.trans (le_of_eq ?_)
  ring

end mode

section energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic model of the potential at `y`. -/
noncomputable def model (a M : ℝ) (y g x : E) : ℝ := a - ⟪g, x - y⟫ + M / 2 * ‖x - y‖ ^ 2

theorem model_smooth (a M : ℝ) (y g : E) : Smooth (model a M y g) (fun x => g - M • (x - y)) M := fun x w => by
  have e1 : x + w - y = (x - y) + w := by abel
  change a - ⟪g, x + w - y⟫ + M / 2 * ‖x + w - y‖ ^ 2 ≤ a - ⟪g, x - y⟫ + M / 2 * ‖x - y‖ ^ 2 - ⟪g - M • (x - y), w⟫ + M / 2 * ‖w‖ ^ 2
  rw [e1]
  generalize x - y = u
  rw [norm_add_sq_real, inner_add_right, inner_sub_left, real_inner_smul_left]
  linarith

/-- The model is nonnegative if the score is not larger than the value of the potential allows. -/
theorem model_nonneg {a M : ℝ} (M0 : 0 < M) {g : E} (hg : ‖g‖ ^ 2 ≤ 2 * M * a) (y x : E) : 0 ≤ model a M y g x := by
  unfold model
  have b := real_inner_le_norm g (x - y)
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * M by positivity)
  nlinarith [sq_nonneg (‖g‖ - M * ‖x - y‖), mul_le_mul_of_nonneg_left b M0.le]

theorem norm_sq_add_le {α : ℝ} (α0 : 0 < α) (a b : E) : ‖a + b‖ ^ 2 ≤ (1 + α) * ‖a‖ ^ 2 + (1 + 1 / α) * ‖b‖ ^ 2 := by
  have t : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by gcongr; exact norm_add_le a b
  have : (1 + α) * ‖a‖ ^ 2 + (1 + 1 / α) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 = (α * ‖a‖ - ‖b‖) ^ 2 / α := by field_simp; ring
  have : 0 ≤ (α * ‖a‖ - ‖b‖) ^ 2 / α := by positivity
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β]

set_option maxHeartbeats 1000000 in
/-- **One step of the energy** for the quadratic model at the midpoint `y`. `x b` is the damped velocity and `w b` the error of the score. -/
theorem energy_at {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {a M h c σ N₂ : ℝ} (M0 : 0 < M) (hM : M * h ^ 2 ≤ 1 - c) (c0 : 0 ≤ c)
    (c1 : c < 1) (hσ : σ ^ 2 = 1 - c ^ 2) {y v g : E} (hg : ‖g‖ ^ 2 ≤ 2 * M * a) {x w : β → E} (hx : ∀ b, ‖x b‖ ≤ ‖v‖)
    (hw : ∑ b, p b * ‖w b‖ ^ 2 ≤ N₂) :
    ∑ b, ENNReal.ofReal (p b) * ∫⁻ ζ, ENNReal.ofReal (model a M y g (y + ((h * (1 + c) / 2) • (x b + h • w b + h • g) + (h / 2 * σ) • ζ)) +
        kc c * ‖c • (x b + h • w b + h • g) + σ • ζ‖ ^ 2) ∂stdGaussian E ≤
      ENNReal.ofReal (a + kc c * ‖v‖ ^ 2 + (3 / 4 * (1 - c ^ 2) * Module.finrank ℝ E + (1 / 2 + 1 / (1 - c)) * (h ^ 2 * N₂))) := by
  obtain ⟨k0, k1⟩ := kc_bd c0 c1.le
  have q0 : 0 < 1 - c ^ 2 := by nlinarith
  have w0 : 0 ≤ M * h ^ 2 := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = σ ^ 2 * (kc c + M * h ^ 2 / 8) := ⟨_, rfl⟩
  have q1 : q ≤ 3 / 4 * (1 - c ^ 2) := by
    rw [hq, hσ]
    have : kc c + M * h ^ 2 / 8 ≤ 3 / 4 := by linarith
    nlinarith
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  let ℓ : β → E := fun b => (-(h / 2 * σ)) • g + (σ * (M * h ^ 2 * (1 + c) / 4 + 2 * kc c * c)) • (x b + h • w b + h • g)
  let A : β → ℝ := fun b => a + (1 + c) / 4 * ‖x b + h • w b‖ ^ 2
  have pt : ∀ b ζ, model a M y g (y + ((h * (1 + c) / 2) • (x b + h • w b + h • g) + (h / 2 * σ) • ζ)) +
      kc c * ‖c • (x b + h • w b + h • g) + σ • ζ‖ ^ 2 ≤ A b + ⟪ℓ b, ζ⟫ + q * ‖ζ‖ ^ 2 := fun b ζ => by
    have e0 : model a M y g y = a := by simp [model]
    have e1 : g - M • (y - y) = g := by simp
    have t := quad (c := c) (σ := σ) (h := h) (model_smooth a M y g) y (x b + h • w b) (x b + h • w b + h • g) (by rw [e1]) ζ (kc c)
    rw [e0, e1] at t
    have u := absorb (h := h) rfl w0 hM c0 c1.le le_rfl (by norm_num) hσ g (x b + h • w b + h • g)
    rw [real_inner_comm] at t
    simp only [A, ℓ, hq]
    linarith
  have i1 : ∀ b, Integrable (fun ζ : E => ⟪ℓ b, ζ⟫) (stdGaussian E) := fun b => (NoiseLimit.gm (ℓ b)).1.integrable (by norm_num)
  have i2 : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
  have j1 : ∀ b, Integrable (fun ζ : E => A b + ⟪ℓ b, ζ⟫) (stdGaussian E) := fun b => (integrable_const _).add (i1 b)
  have j2 : Integrable (fun ζ : E => q * ‖ζ‖ ^ 2) (stdGaussian E) := i2.const_mul _
  have jt : ∀ b, Integrable (fun ζ : E => A b + ⟪ℓ b, ζ⟫ + q * ‖ζ‖ ^ 2) (stdGaussian E) := fun b => (j1 b).add j2
  have vt : ∀ b, ∫ ζ : E, (A b + ⟪ℓ b, ζ⟫ + q * ‖ζ‖ ^ 2) ∂stdGaussian E = A b + q * Module.finrank ℝ E := fun b => by
    have e1 : ∫ ζ : E, (A b + ⟪ℓ b, ζ⟫ + q * ‖ζ‖ ^ 2) ∂stdGaussian E = ∫ ζ : E, (A b + ⟪ℓ b, ζ⟫) ∂stdGaussian E + ∫ ζ : E, q * ‖ζ‖ ^ 2 ∂stdGaussian E :=
      integral_add (j1 b) j2
    have e2 : ∫ ζ : E, (A b + ⟪ℓ b, ζ⟫) ∂stdGaussian E = ∫ _ζ : E, A b ∂stdGaussian E + ∫ ζ : E, ⟪ℓ b, ζ⟫ ∂stdGaussian E :=
      integral_add (integrable_const _) (i1 b)
    rw [e1, e2, (NoiseLimit.gm (ℓ b)).2.1, integral_const_mul, SphereMoments.norm_moments.1, integral_const, probReal_univ]
    simp
  have nn : ∀ b ζ, 0 ≤ A b + ⟪ℓ b, ζ⟫ + q * ‖ζ‖ ^ 2 := fun b ζ =>
    le_trans (add_nonneg (model_nonneg M0 hg _ _) (mul_nonneg k0.le (sq_nonneg _))) (pt b ζ)
  have one : ∀ b, ENNReal.ofReal (p b) * ∫⁻ ζ, ENNReal.ofReal (model a M y g (y + ((h * (1 + c) / 2) • (x b + h • w b + h • g) + (h / 2 * σ) • ζ)) +
        kc c * ‖c • (x b + h • w b + h • g) + σ • ζ‖ ^ 2) ∂stdGaussian E ≤ ENNReal.ofReal (p b * (A b + q * Module.finrank ℝ E)) := fun b => by
    rw [ENNReal.ofReal_mul (p0 b), ← vt b, ofReal_integral_eq_lintegral_ofReal (jt b) (.of_forall (nn b))]
    exact mul_le_mul' le_rfl (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (pt b ζ))
  refine (sum_le_sum fun b _ => one b).trans ?_
  have An : ∀ b, 0 ≤ A b + q * Module.finrank ℝ E := fun b => by rw [← vt b]; exact integral_nonneg (nn b)
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (p0 b) (An b)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - c ^ 2) / 4 := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; positivity
  have k : ∀ b, p b * (A b + q * Module.finrank ℝ E) ≤
      p b * (a + kc c * ‖v‖ ^ 2 + q * Module.finrank ℝ E) + (1 + c) / 4 * (1 + 1 / α) * h ^ 2 * (p b * ‖w b‖ ^ 2) := fun b => by
    have y1 := norm_sq_add_le α0 (x b) (h • w b)
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs] at y1
    have y2 : ‖x b‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr; exact hx b
    have y3 : (1 + c) / 4 * ‖x b + h • w b‖ ^ 2 ≤ kc c * ‖v‖ ^ 2 + (1 + c) / 4 * (1 + 1 / α) * h ^ 2 * ‖w b‖ ^ 2 := by
      have e : kc c = (1 + c) / 4 * (1 + α) := by rw [hα]; rfl
      rw [e]
      calc _ ≤ (1 + c) / 4 * ((1 + α) * ‖x b‖ ^ 2 + (1 + 1 / α) * (h ^ 2 * ‖w b‖ ^ 2)) := by gcongr
        _ ≤ (1 + c) / 4 * ((1 + α) * ‖v‖ ^ 2 + (1 + 1 / α) * (h ^ 2 * ‖w b‖ ^ 2)) := by gcongr
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left y3 (p0 b)
    simp only [A]
    linarith
  refine (sum_le_sum fun b _ => k b).trans ?_
  rw [sum_add_distrib, ← sum_mul, p1, one_mul, ← mul_sum]
  have z1 : (1 + c) / 4 * (1 + 1 / α) ≤ 1 / 2 + 1 / (1 - c) := by
    have c2 : 0 < 1 - c := by linarith
    have : (1 + c) / 4 * (1 + 1 / α) = (1 + c) / 4 + 1 / (1 - c) := by
      rw [hα]; have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
      rw [this]; field_simp
    rw [this]; linarith
  have z0 : 0 ≤ ∑ b, p b * ‖w b‖ ^ 2 := sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
  have z2 : (1 + c) / 4 * (1 + 1 / α) * h ^ 2 * ∑ b, p b * ‖w b‖ ^ 2 ≤ (1 / 2 + 1 / (1 - c)) * (h ^ 2 * N₂) := by
    calc _ = (1 + c) / 4 * (1 + 1 / α) * (h ^ 2 * ∑ b, p b * ‖w b‖ ^ 2) := by ring
      _ ≤ (1 / 2 + 1 / (1 - c)) * (h ^ 2 * N₂) := by
        have : 0 ≤ 1 / 2 + 1 / (1 - c) := by have : 0 < 1 - c := by linarith
                                             positivity
        gcongr
  have z3 := mul_le_mul_of_nonneg_right q1 D0
  linarith

end energy

end RTS.RateVisit
