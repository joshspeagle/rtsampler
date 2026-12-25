import RTS.Langevin.GeneralTargets.CoupledRun
/-!
# A function that shrinks as long as it is small (paper: `thm:long-langevin`)

`lawAt F ν μ n` is the law of a chain with the step `F` after `n` steps from the start law `μ`. The step uses one random input with the law `ν`.
`two f g` is the pair of two chains that use the same random input.

The function `φ` is the distance of two chains. Its mean shrinks in one step up to a small error, but only from states with `φ ≤ δ`. The chain may
leave this set. This module bounds the mean of `min φ δ` for all times without stopping times:

* `cut_mean`: the mean of `min V d` grows at most by the error in each step, from every state, because it is at most `d`. With `V = φ ^ q` this
  bounds the probability of `φ > δ` by a number that is linear in the time, with an error of the order `q`;
* `cut_rate`: if `V` shrinks by the factor `1 - a`, the errors do not add up, and the states with `V > d` cost at most `d` times their probability;
* `long`: both together.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.LngRec
open CostSequential (draws next)
open GrowRuns (run run_meas)
open GelRun (run_joint)

variable {S N : Type*} [MeasurableSpace S] [MeasurableSpace N] {F : S → N → S} {ν : Measure N} [IsProbabilityMeasure ν] {μ : Measure S}

/-! ### The law of a chain -/

/-- **The law of the chain after `n` steps** from a start with the law `μ`. -/
noncomputable def lawAt (F : S → N → S) (ν : Measure N) (μ : Measure S) : ℕ → Measure S
  | 0 => μ
  | n + 1 => ((lawAt F ν μ n).prod ν).map fun q => F q.1 q.2

instance lawAt_sfinite [SFinite μ] (n : ℕ) : SFinite (lawAt F ν μ n) := by
  induction n with
  | zero => simpa only [lawAt]
  | succ n ih => rw [lawAt]; infer_instance

theorem lawAt_step (mF : Measurable fun q : S × N => F q.1 q.2) {f : S → ℝ≥0∞} (mf : Measurable f) (n : ℕ) :
    ∫⁻ s, f s ∂lawAt F ν μ (n + 1) = ∫⁻ s, ∫⁻ ζ, f (F s ζ) ∂ν ∂lawAt F ν μ n := by
  rw [lawAt, lintegral_map mf mF, lintegral_prod (fun q : S × N => f (F q.1 q.2)) (mf.comp mF).aemeasurable]

/-- The mean along a run is the mean with respect to `lawAt`. -/
theorem lawAt_run (mF : Measurable fun q : S × N => F q.1 q.2) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s₀ : Ω → S}
    (m₀ : Measurable s₀) (n : ℕ) : ∀ {f : S → ℝ≥0∞}, Measurable f →
      ∫⁻ p, ∫⁻ ω, f (run F (s₀ p) ω n) ∂draws ν ∂P = ∫⁻ s, f s ∂lawAt F ν (P.map s₀) n := by
  induction n with
  | zero => intro f mf; simp only [GrowRuns.run, lintegral_const, measure_univ, mul_one, lawAt]; rw [lintegral_map mf m₀]
  | succ n ih =>
    intro f mf
    have mg : Measurable fun s => ∫⁻ ζ, f (F s ζ) ∂ν := (mf.comp mF).lintegral_prod_right'
    rw [lawAt_step mF mf, ← ih mg]
    exact lintegral_congr fun p => next (run_meas mF (s₀ p) n) (f := fun q => f (F q.1 q.2)) (mf.comp mF)

/-- A part of the state that is a chain itself. -/
theorem lawAt_map [SFinite μ] (mF : Measurable fun q : S × N => F q.1 q.2) {W : Type*} [MeasurableSpace W] {G : W → N → W}
    (mG : Measurable fun q : W × N => G q.1 q.2) {g : S → W} (mg : Measurable g) (h : ∀ s ζ, g (F s ζ) = G (g s) ζ) (n : ℕ) :
    (lawAt F ν μ n).map g = lawAt G ν (μ.map g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lawAt, lawAt, ← ih, map_map mg mF]
    have e : (g ∘ fun q : S × N => F q.1 q.2) = (fun q : W × N => G q.1 q.2) ∘ Prod.map g id := funext fun q => h q.1 q.2
    rw [e, ← map_map mG (mg.prodMap measurable_id), ← Measure.map_prod_map _ _ mg measurable_id, Measure.map_id]

/-- A bound for the density of the start holds at all times if every step preserves the reference law. -/
theorem lawAt_le [SFinite μ] {ρ : Measure S} [SFinite ρ] (hF : MeasurePreserving (fun q : S × N => F q.1 q.2) (ρ.prod ν) ρ) {κ : ℝ≥0∞}
    (h : μ ≤ κ • ρ) (n : ℕ) : lawAt F ν μ n ≤ κ • ρ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [lawAt]
    refine (map_mono (Measure.prod_mono ih le_rfl) hF.measurable).trans (le_of_eq ?_)
    rw [Measure.prod_smul_left, Measure.map_smul (hf := hF.measurable.aemeasurable), hF.map_eq]

/-! ### Two chains with the same random input -/

section two
variable {Z W : Type*} {f : Z → N → Z} {g : W → N → W}

/-- Two chains that use the same random input. -/
def two (f : Z → N → Z) (g : W → N → W) (p : Z × W) (ζ : N) : Z × W := (f p.1 ζ, g p.2 ζ)

omit [MeasurableSpace N] in
theorem run_two (p : Z × W) (ω : ℕ → N) (n : ℕ) : run (two f g) p ω n = (run f p.1 ω n, run g p.2 ω n) := by
  induction n with
  | zero => rfl
  | succ n ih => change two f g (run (two f g) p ω n) (ω n) = _; rw [ih]; rfl

variable [MeasurableSpace Z] [MeasurableSpace W]

theorem two_meas (mf : Measurable fun q : Z × N => f q.1 q.2) (mg : Measurable fun q : W × N => g q.1 q.2) :
    Measurable fun q : (Z × W) × N => two f g q.1 q.2 :=
  (mf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (mg.comp (measurable_fst.snd.prodMk measurable_snd))

/-- The mean of a function of the second chain, if this chain keeps the law `ρ` and its start has a density of at most `κ`. -/
theorem snd_mean {μ : Measure (Z × W)} [SFinite μ] (mf : Measurable fun q : Z × N => f q.1 q.2) (mg : Measurable fun q : W × N => g q.1 q.2)
    {ρ : Measure W} [SFinite ρ] (hg : MeasurePreserving (fun q : W × N => g q.1 q.2) (ρ.prod ν) ρ) {κ : ℝ≥0∞} (h : μ.map Prod.snd ≤ κ • ρ)
    {F : W → ℝ≥0∞} (mF : Measurable F) (n : ℕ) : ∫⁻ p, F p.2 ∂lawAt (two f g) ν μ n ≤ κ * ∫⁻ w, F w ∂ρ := by
  rw [← lintegral_map mF measurable_snd, lawAt_map (two_meas mf mg) mg measurable_snd (fun _ _ => rfl) n]
  refine (lintegral_mono' (lawAt_le hg h n) le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]

end two

/-! ### The recursion -/

variable {V j : S → ℝ≥0∞} {d : ℝ≥0∞}

/-- **The part below the level `d` grows at most by the errors**, from every state. -/
theorem cut_mean (mF : Measurable fun q : S × N => F q.1 q.2) (mV : Measurable V)
    (h : ∀ s, V s ≤ d → ∫⁻ ζ, V (F s ζ) ∂ν ≤ V s + j s) {n : ℕ} {K : ℝ≥0∞} (hj : ∀ k < n, ∫⁻ s, j s ∂lawAt F ν μ k ≤ K) :
    ∀ k ≤ n, ∫⁻ s, min (V s) d ∂lawAt F ν μ k ≤ ∫⁻ s, min (V s) d ∂μ + k * K := by
  have mc : Measurable fun s => min (V s) d := mV.min measurable_const
  intro k
  induction k with
  | zero => intro _; simp [lawAt]
  | succ k ih =>
    intro hk
    have p : ∀ s, ∫⁻ ζ, min (V (F s ζ)) d ∂ν ≤ min (V s) d + j s := fun s => by
      rcases le_or_gt (V s) d with c | c
      · rw [min_eq_left c]; exact (lintegral_mono fun ζ => min_le_left _ _).trans (h s c)
      · rw [min_eq_right c.le]
        refine (lintegral_mono fun ζ => min_le_right _ _).trans ?_
        rw [lintegral_const, measure_univ, mul_one]; exact le_self_add
    rw [lawAt_step mF mc]
    refine (lintegral_mono p).trans ?_
    rw [lintegral_add_left mc]
    refine (add_le_add (ih (by omega)) (hj k (by omega))).trans (le_of_eq ?_)
    push_cast; ring

/-- A recursion with a factor below one. -/
theorem geo {e : ℕ → ℝ≥0∞} {a K c : ℝ≥0∞} (a1 : a ≤ 1) {n : ℕ} (h : ∀ k < n, e (k + 1) ≤ (1 - a) * e k + a * K + a * c) :
    ∀ k ≤ n, e k ≤ e 0 + K + c := by
  have s : ∀ x : ℝ≥0∞, (1 - a) * x + a * x = x := fun x => by rw [← add_mul, tsub_add_cancel_of_le a1, one_mul]
  intro k
  induction k with
  | zero => intro _; rw [add_assoc]; exact le_self_add
  | succ k ih =>
    intro hk
    calc e (k + 1) ≤ (1 - a) * e k + a * K + a * c := h k (by omega)
      _ ≤ (1 - a) * (e 0 + K + c) + a * K + a * c := by gcongr; exact ih (by omega)
      _ = (1 - a) * e 0 + ((1 - a) * K + a * K) + ((1 - a) * c + a * c) := by ring
      _ = (1 - a) * e 0 + K + c := by rw [s, s]
      _ ≤ 1 * e 0 + K + c := by gcongr; exact tsub_le_self
      _ = _ := by rw [one_mul]

/-- **The part below the level `d` with a contraction.** The states above the level cost `d` times their probability. -/
theorem cut_rate (mF : Measurable fun q : S × N => F q.1 q.2) (mV : Measurable V) {a : ℝ≥0∞} (a1 : a ≤ 1)
    (h : ∀ s, V s ≤ d → ∫⁻ ζ, V (F s ζ) ∂ν ≤ (1 - a) * V s + j s) {n : ℕ} {K p : ℝ≥0∞}
    (hj : ∀ k < n, ∫⁻ s, j s ∂lawAt F ν μ k ≤ a * K) (hp : ∀ k < n, lawAt F ν μ k {s | d < V s} ≤ p) :
    ∫⁻ s, min (V s) d ∂lawAt F ν μ n ≤ ∫⁻ s, min (V s) d ∂μ + K + d * p := by
  have mc : Measurable fun s => min (V s) d := mV.min measurable_const
  have mb : MeasurableSet {s | d < V s} := measurableSet_lt measurable_const mV
  have s1 : ∀ x : ℝ≥0∞, (1 - a) * x + a * x = x := fun x => by rw [← add_mul, tsub_add_cancel_of_le a1, one_mul]
  refine geo (e := fun k => ∫⁻ s, min (V s) d ∂lawAt F ν μ k) a1 (n := n) (fun k hk => ?_) n le_rfl
  have q : ∀ s, ∫⁻ ζ, min (V (F s ζ)) d ∂ν ≤ (1 - a) * min (V s) d + {s | d < V s}.indicator (fun _ => a * d) s + j s := fun s => by
    rcases le_or_gt (V s) d with c | c
    · rw [min_eq_left c, Set.indicator_of_notMem (by simpa using c), add_zero]
      exact (lintegral_mono fun ζ => min_le_left _ _).trans (h s c)
    · rw [min_eq_right c.le, Set.indicator_of_mem (by exact c), s1]
      refine (lintegral_mono fun ζ => min_le_right _ _).trans ?_
      rw [lintegral_const, measure_univ, mul_one]; exact le_self_add
  have m1 : Measurable fun s => (1 - a) * min (V s) d := mc.const_mul _
  have m2 : Measurable fun s => {s | d < V s}.indicator (fun _ => a * d) s := measurable_const.indicator mb
  rw [lawAt_step mF mc]
  refine (lintegral_mono q).trans ?_
  have m3 : Measurable fun s => (1 - a) * min (V s) d + {s | d < V s}.indicator (fun _ => a * d) s := m1.add m2
  rw [lintegral_add_left m3, lintegral_add_left m1, lintegral_const_mul _ mc, lintegral_indicator_const mb]
  calc _ ≤ (1 - a) * ∫⁻ s, min (V s) d ∂lawAt F ν μ k + a * d * p + a * K := by gcongr; exacts [hp k hk, hj k hk]
    _ = _ := by ring

variable {φ : S → ℝ} {δ a : ℝ} {q n : ℕ} {j₁ jq : S → ℝ≥0∞} {K₁ Kq : ℝ≥0∞}

/-- **Long times.** From every state with `φ ≤ δ` one step shrinks the mean of `φ` by the factor `1 - a`, up to `j₁`, and does not increase the
mean of `φ ^ q`, up to `jq`. Then the mean of `min φ δ` after `n` steps has a bound in which only the term with the power `q` grows with `n`. -/
theorem long (mF : Measurable fun q : S × N => F q.1 q.2) (mφ : Measurable φ) (φ0 : ∀ s, 0 ≤ φ s) (δ0 : 0 < δ) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (h₁ : ∀ s, φ s ≤ δ → ∫⁻ ζ, ENNReal.ofReal (φ (F s ζ)) ∂ν ≤ ENNReal.ofReal ((1 - a) * φ s) + j₁ s)
    (hq : ∀ s, φ s ≤ δ → ∫⁻ ζ, ENNReal.ofReal (φ (F s ζ) ^ q) ∂ν ≤ ENNReal.ofReal (φ s ^ q) + jq s)
    (J₁ : ∀ k < n, ∫⁻ s, j₁ s ∂lawAt F ν μ k ≤ ENNReal.ofReal a * K₁) (Jq : ∀ k < n, ∫⁻ s, jq s ∂lawAt F ν μ k ≤ Kq) :
    ∫⁻ s, ENNReal.ofReal (min (φ s) δ) ∂lawAt F ν μ n ≤ ∫⁻ s, ENNReal.ofReal (φ s) ∂μ + K₁ +
      ENNReal.ofReal δ * ((∫⁻ s, ENNReal.ofReal (φ s ^ q) ∂μ + n * Kq) / ENNReal.ofReal (δ ^ q)) := by
  have mq : Measurable fun s => ENNReal.ofReal (φ s ^ q) := (mφ.pow_const q).ennreal_ofReal
  have dq : 0 < δ ^ q := by positivity
  have level : ∀ s, ENNReal.ofReal (φ s) ≤ ENNReal.ofReal δ ↔ φ s ≤ δ := fun s => ENNReal.ofReal_le_ofReal_iff δ0.le
  -- the probability of the states above the level
  have far : ∀ k < n, lawAt F ν μ k {s | ENNReal.ofReal δ < ENNReal.ofReal (φ s)} ≤
      (∫⁻ s, ENNReal.ofReal (φ s ^ q) ∂μ + n * Kq) / ENNReal.ofReal (δ ^ q) := fun k hk => by
    have c : ∀ s, min (ENNReal.ofReal (φ s ^ q)) (ENNReal.ofReal (δ ^ q)) ≤ ENNReal.ofReal (φ s ^ q) := fun s => min_le_left _ _
    have b : ∫⁻ s, min (ENNReal.ofReal (φ s ^ q)) (ENNReal.ofReal (δ ^ q)) ∂lawAt F ν μ k ≤ ∫⁻ s, ENNReal.ofReal (φ s ^ q) ∂μ + n * Kq := by
      have hq' : ∀ s, min (ENNReal.ofReal (φ s ^ q)) (ENNReal.ofReal (δ ^ q)) ≤ ENNReal.ofReal (δ ^ q) := fun s => min_le_right _ _
      rcases Nat.eq_zero_or_pos q with z | q0
      · subst z
        have h0 : ∀ s, ENNReal.ofReal (φ s ^ 0) ≤ ENNReal.ofReal (δ ^ 0) → ∫⁻ ζ, ENNReal.ofReal (φ (F s ζ) ^ 0) ∂ν ≤ ENNReal.ofReal (φ s ^ 0) + jq s :=
          fun s _ => by simp
        refine (cut_mean mF mq h0 Jq k hk.le).trans ?_
        gcongr
        exact min_le_left _ _
      · have h0 : ∀ s, ENNReal.ofReal (φ s ^ q) ≤ ENNReal.ofReal (δ ^ q) → ∫⁻ ζ, ENNReal.ofReal (φ (F s ζ) ^ q) ∂ν ≤ ENNReal.ofReal (φ s ^ q) + jq s :=
          fun s hs => hq s ((pow_le_pow_iff_left₀ (φ0 s) δ0.le q0.ne').mp ((ENNReal.ofReal_le_ofReal_iff dq.le).mp hs))
        refine (cut_mean mF mq h0 Jq k hk.le).trans ?_
        gcongr
        exact min_le_left _ _
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using dq)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine le_trans ?_ b
    refine le_trans ?_ (mul_meas_ge_le_lintegral (mq.min measurable_const) (ENNReal.ofReal (δ ^ q)))
    refine mul_le_mul_right (measure_mono fun s hs => ?_) _
    have hs' : δ < φ s := by
      have := mt (level s).mpr (not_le.mpr hs)
      exact not_le.mp this
    exact le_min (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ δ0.le hs'.le q)) le_rfl
  have sub : ENNReal.ofReal (1 - a) = 1 - ENNReal.ofReal a := by rw [ENNReal.ofReal_sub _ a0, ENNReal.ofReal_one]
  have r := cut_rate (V := fun s => ENNReal.ofReal (φ s)) (d := ENNReal.ofReal δ) (a := ENNReal.ofReal a) (j := j₁) mF mφ.ennreal_ofReal
    (by simpa using a1) (fun s hs => by
      rw [← sub, ← ENNReal.ofReal_mul (by linarith)]; exact h₁ s ((level s).mp hs)) J₁ far
  have e : ∀ s, ENNReal.ofReal (min (φ s) δ) = min (ENNReal.ofReal (φ s)) (ENNReal.ofReal δ) := fun s => ENNReal.ofReal_min _ _
  simp only [e]
  refine r.trans ?_
  gcongr
  exact min_le_left _ _

end RTS.LngRec
