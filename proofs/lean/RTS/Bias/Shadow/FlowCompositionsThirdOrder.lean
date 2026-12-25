import RTS.Bias.Shadow.UniformTaylorExpansions
import RTS.Dynamics.Step.RayTracer

/-!
# Compositions of two flows to third order (paper: `prop:palindromic`, `thm:shadow`)

`Pair` collects two flows `A` (the drift) and `B` (the kick), the function `q = u·s`, its first and second
derivatives along the flows, and the energies `GA`, `GB` that the flows add. A word is a list of sub-moves
(`Sampler.Sub`), and the step of size `h` runs the sub-move `a` for the time `h a`.

`jet_word` expands `q`, `A q`, `B q` and the energy along a word. The coefficients are the path functionals
`Path` of the word. `defect_o` shows that the density `exp (-h² φ) ρ₀` with
`φ = -α₂ A q + β₂ B q`, `α₂ = I_A/2 - 1/6`, `β₂ = I_B/2 - 1/6` has a one-step defect `o(h³)` for every
word with drift arcs and kick arcs of sum `1` and `M = 1/2`, and palindromes satisfy `M = 1/2`.
-/

open Set Filter Topology Finset
open RTS.ShadowTaylor RTS.Sampler

namespace RTS.ShadowWord

variable {X : Type*} [TopologicalSpace X]

/-! ### Taylor's formula at a moving point -/

theorem taylor_family (n : ℕ) : ∀ (g : ℕ → ℝ → X → ℝ) (z₀ : X),
    (∀ i < n, ∀ z t, HasDerivAt (fun t => g i t z) (g (i + 1) t z) t) →
    ContinuousAt (fun p : ℝ × X => g n p.1 p.2) (0, z₀) → ∀ δ > 0, ∀ᶠ p in 𝓝 ((0 : ℝ), z₀),
      |g 0 p.1 p.2 - ∑ i ∈ range (n + 1), g i 0 p.2 / i.factorial * p.1 ^ i| ≤ δ * |p.1| ^ n := by
  induction n with
  | zero =>
    intro g z₀ _ hc δ hδ
    have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), |g 0 p.1 p.2 - g 0 0 z₀| < δ / 2 := by
      have := Metric.tendsto_nhds.mp hc.tendsto (δ / 2) (by positivity)
      simpa [Real.dist_eq] using this
    have h2 : Tendsto (fun p : ℝ × X => ((0 : ℝ), p.2)) (𝓝 (0, z₀)) (𝓝 (0, z₀)) :=
      (by fun_prop : Continuous fun p : ℝ × X => ((0 : ℝ), p.2)).tendsto (0, z₀)
    filter_upwards [h1, h2.eventually h1] with p a b
    simp only [zero_add, sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [show g 0 p.1 p.2 - g 0 0 p.2 = (g 0 p.1 p.2 - g 0 0 z₀) - (g 0 0 p.2 - g 0 0 z₀) by ring]
    have := abs_sub (g 0 p.1 p.2 - g 0 0 z₀) (g 0 0 p.2 - g 0 0 z₀)
    linarith
  | succ n ih =>
    intro g z₀ hd hc δ hδ
    have h1 := ih (fun i => g (i + 1)) z₀ (fun i hi => hd (i + 1) (by omega)) hc δ hδ
    obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.mp (nhds_prod_eq (x := (0 : ℝ)) (y := z₀) ▸ h1)
    obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.mp ha
    rw [nhds_prod_eq]
    refine Filter.eventually_prod_iff.mpr ⟨fun t => |t| < τ, ?_, pb, hb, fun {t} ht {z} hz => ?_⟩
    · exact Metric.eventually_nhds_iff.mpr ⟨τ, hτ, fun {t} ht => by simpa [Real.dist_eq] using ht⟩
    refine gain_abs (f := fun t => g 0 t z)
      (p := fun t => ∑ i ∈ range (n + 1 + 1), g i 0 z / i.factorial * t ^ i)
      (f' := fun t => g 1 t z) (p' := fun t => ∑ i ∈ range (n + 1), g (i + 1) 0 z / i.factorial * t ^ i) n hδ.le
      (fun u _ => hd 0 (by omega) z u) (fun u => ?_) ?_
      (fun u hu => hab (hball (by rw [Real.dist_eq, sub_zero]; exact hu.trans_lt ht)) hz)
    · simp only [sum_range_succ' _ (n + 1)]
      have : HasDerivAt (fun t : ℝ => ∑ i ∈ range (n + 1), g (i + 1) 0 z / (i + 1).factorial * t ^ (i + 1))
          (∑ i ∈ range (n + 1), g (i + 1) 0 z / i.factorial * u ^ i) u := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        refine ((hasDerivAt_pow (k + 1) u).const_mul _).congr_deriv ?_
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      simpa using this.add_const (g 0 0 z / (0 : ℕ).factorial * u ^ 0)
    · simp [sum_range_succ']

/-- One sub-move from a moving point `Z h → z₀`, with an error that is `o(h^n)`. -/
theorem one_step (n : ℕ) (g : ℕ → ℝ → X → ℝ) (z₀ : X)
    (hd : ∀ i < n, ∀ z t, HasDerivAt (fun t => g i t z) (g (i + 1) t z) t)
    (hc : ContinuousAt (fun p : ℝ × X => g n p.1 p.2) (0, z₀)) {Z : ℝ → X} (hZ : Tendsto Z (𝓝 0) (𝓝 z₀)) (a : ℝ) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h,
      g 0 (h * a) (Z h) = ∑ i ∈ range (n + 1), g i 0 (Z h) / i.factorial * (h * a) ^ i + h ^ n * ε h := by
  refine ⟨fun h => (g 0 (h * a) (Z h) - ∑ i ∈ range (n + 1), g i 0 (Z h) / i.factorial * (h * a) ^ i) / h ^ n,
    ?_, fun h => ?_⟩
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    have h1 := taylor_family n g z₀ hd hc (δ / (|a| ^ n + 1)) (by positivity)
    have h2 : Tendsto (fun h : ℝ => (h * a, Z h)) (𝓝 0) (𝓝 (0, z₀)) := by
      refine Tendsto.prodMk_nhds ?_ hZ
      have : Tendsto (fun h : ℝ => h * a) (𝓝 0) (𝓝 (0 * a)) := (by fun_prop : Continuous fun h : ℝ => h * a).tendsto 0
      rwa [zero_mul] at this
    filter_upwards [h2.eventually h1] with h hh
    rw [Real.dist_eq, sub_zero, abs_div, abs_pow]
    rcases eq_or_ne h 0 with rfl | h0
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hδ
      · simp [hn.ne', hδ]
    · have hp : 0 < |h| ^ n := by positivity
      rw [div_lt_iff₀ hp]
      refine hh.trans_lt ?_
      rw [abs_mul, mul_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hδ hp, abs_nonneg (a ^ n), pow_nonneg (abs_nonneg a) n]
  · rcases eq_or_ne h 0 with rfl | h0
    · simp [sum_range_succ']
    · field_simp; ring

/-! ### Two flows -/

/-- Two flows, a function `q`, its derivatives along the flows up to the second order, and the energies
that the flows add. The order of `A` and `B` in the mixed second derivative does not matter. -/
structure Pair (X : Type*) [TopologicalSpace X] where
  /-- the first flow (drift) -/
  A : ℝ → X → X
  /-- the second flow (kick) -/
  B : ℝ → X → X
  /-- energy added by the first flow -/
  GA : ℝ → X → ℝ
  /-- energy added by the second flow -/
  GB : ℝ → X → ℝ
  /-- the rate of the energy -/
  q : X → ℝ
  /-- `A q` -/
  qA : X → ℝ
  /-- `B q` -/
  qB : X → ℝ
  /-- `A A q` -/
  qAA : X → ℝ
  /-- `A B q = B A q` -/
  qAB : X → ℝ
  /-- `B B q` -/
  qBB : X → ℝ
  contA : Continuous fun p : ℝ × X => A p.1 p.2
  contB : Continuous fun p : ℝ × X => B p.1 p.2
  A0 : ∀ z, A 0 z = z
  B0 : ∀ z, B 0 z = z
  An : ∀ t z, A (-t) (A t z) = z
  Bn : ∀ t z, B (-t) (B t z) = z
  GA0 : ∀ z, GA 0 z = 0
  GB0 : ∀ z, GB 0 z = 0
  GAn : ∀ t z, GA (-t) (A t z) = -GA t z
  GBn : ∀ t z, GB (-t) (B t z) = -GB t z
  dGA : ∀ z t, HasDerivAt (fun t => GA t z) (-q (A t z)) t
  dGB : ∀ z t, HasDerivAt (fun t => GB t z) (q (B t z)) t
  Aq : ∀ z t, HasDerivAt (fun t => q (A t z)) (qA (A t z)) t
  AqA : ∀ z t, HasDerivAt (fun t => qA (A t z)) (qAA (A t z)) t
  AqB : ∀ z t, HasDerivAt (fun t => qB (A t z)) (qAB (A t z)) t
  Bq : ∀ z t, HasDerivAt (fun t => q (B t z)) (qB (B t z)) t
  BqA : ∀ z t, HasDerivAt (fun t => qA (B t z)) (qAB (B t z)) t
  BqB : ∀ z t, HasDerivAt (fun t => qB (B t z)) (qBB (B t z)) t
  cAA : Continuous qAA
  cAB : Continuous qAB
  cBB : Continuous qBB

variable (P : Pair X)

/-- One sub-move of a step of size `h`. -/
def Pair.act (h : ℝ) : Sub → X → X
  | .drift a, z => P.A (h * a) z
  | .kick a, z => P.B (h * a) z

/-- The energy added by one sub-move. -/
def Pair.en (h : ℝ) : Sub → X → ℝ
  | .drift a, z => P.GA (h * a) z
  | .kick a, z => P.GB (h * a) z

/-- A step of size `h`. The first sub-move of the list acts first. -/
def Pair.run (h : ℝ) : List Sub → X → X
  | [], z => z
  | m :: l, z => Pair.run h l (P.act h m z)

/-- The energy error of a step of size `h`. -/
def Pair.eng (h : ℝ) : List Sub → X → ℝ
  | [], _ => 0
  | m :: l, z => P.en h m z + Pair.eng h l (P.act h m z)

/-- The modifier with the constants `α` and `β`. -/
def Pair.phi (α β : ℝ) (z : X) : ℝ := -α * P.qA z + β * P.qB z

/-- The one-step defect of `exp (-h² φ) ρ₀`. -/
def Pair.dfc (α β : ℝ) (l : List Sub) (h : ℝ) (z : X) : ℝ :=
  P.eng h l z + h ^ 2 * (P.phi α β (P.run h l z) - P.phi α β z)

theorem Pair.run_append (h : ℝ) (l l' : List Sub) (z : X) : P.run h (l ++ l') z = P.run h l' (P.run h l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih => exact ih _

theorem Pair.eng_append (h : ℝ) (l l' : List Sub) (z : X) :
    P.eng h (l ++ l') z = P.eng h l z + P.eng h l' (P.run h l z) := by
  induction l generalizing z with
  | nil => simp [Pair.eng, Pair.run]
  | cons m l ih => simp only [List.cons_append, Pair.eng, Pair.run, ih]; ring

theorem Pair.act_neg (h : ℝ) (m : Sub) (z : X) : P.act (-h) m (P.act h m z) = z := by
  cases m with
  | drift a => simp only [Pair.act, neg_mul]; exact P.An _ _
  | kick a => simp only [Pair.act, neg_mul]; exact P.Bn _ _

theorem Pair.en_neg (h : ℝ) (m : Sub) (z : X) : P.en (-h) m (P.act h m z) = -P.en h m z := by
  cases m with
  | drift a => simp only [Pair.act, Pair.en, neg_mul]; exact P.GAn _ _
  | kick a => simp only [Pair.act, Pair.en, neg_mul]; exact P.GBn _ _

/-- The reversed word with the step `-h` undoes the word with the step `h`. -/
theorem Pair.run_rev (h : ℝ) (l : List Sub) (z : X) : P.run (-h) l.reverse (P.run h l z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih =>
    rw [List.reverse_cons, P.run_append]
    change P.act (-h) m (P.run (-h) l.reverse (P.run h l (P.act h m z))) = z
    rw [ih, P.act_neg]

theorem Pair.eng_rev (h : ℝ) (l : List Sub) (z : X) : P.eng (-h) l.reverse (P.run h l z) = -P.eng h l z := by
  induction l generalizing z with
  | nil => simp [Pair.eng]
  | cons m l ih =>
    rw [List.reverse_cons, P.eng_append]
    change P.eng (-h) l.reverse (P.run h l (P.act h m z)) +
      P.eng (-h) [m] (P.run (-h) l.reverse (P.run h l (P.act h m z))) = _
    rw [ih, P.run_rev]
    simp only [Pair.eng, P.en_neg, add_zero]; ring

/-- Palindromic symmetry `𝔡_{-h}(Ψ_h z) = -𝔡_h(z)`. -/
theorem Pair.dfc_rev (α β : ℝ) {l : List Sub} (hl : l.reverse = l) (h : ℝ) (z : X) :
    P.dfc α β l (-h) (P.run h l z) = -P.dfc α β l h z := by
  have h1 := P.run_rev h l z
  have h2 := P.eng_rev h l z
  rw [hl] at h1 h2
  simp only [Pair.dfc, h1, h2]; ring

/-! ### Path functionals -/

/-- Drift so far, kick so far, and the sums `M = ∑ p b`, `I_A = ∑ p² b` over the kicks `b` and `I_B = ∑ r² a`
over the drifts `a`, with the arcs `p` and `r` just before the sub-move. -/
@[ext] structure Path where
  /-- drift so far -/
  p : ℝ
  /-- kick so far -/
  r : ℝ
  /-- `∑ p b` over the kicks -/
  M : ℝ
  /-- `∑ p² b` over the kicks -/
  IA : ℝ
  /-- `∑ r² a` over the drifts -/
  IB : ℝ

/-- One more sub-move. -/
def Path.add (s : Path) : Sub → Path
  | .drift a => ⟨s.p + a, s.r, s.M, s.IA, s.IB + s.r ^ 2 * a⟩
  | .kick b => ⟨s.p, s.r + b, s.M + s.p * b, s.IA + s.p ^ 2 * b, s.IB⟩

/-- The path functionals of a word. -/
def path (l : List Sub) : Path := l.foldl Path.add ⟨0, 0, 0, 0, 0⟩

theorem foldl_eq (l : List Sub) (s : Path) : (l.foldl Path.add s).p = s.p + (path l).p ∧
    (l.foldl Path.add s).r = s.r + (path l).r ∧
    (l.foldl Path.add s).M = s.M + s.p * (path l).r + (path l).M := by
  induction l generalizing s with
  | nil => simp [path]
  | cons m l ih =>
    obtain ⟨a1, a2, a3⟩ := ih (s.add m)
    obtain ⟨b1, b2, b3⟩ := ih (Path.add ⟨0, 0, 0, 0, 0⟩ m)
    have e : path (m :: l) = l.foldl Path.add (Path.add ⟨0, 0, 0, 0, 0⟩ m) := rfl
    rw [List.foldl_cons, a1, a2, a3, e, b1, b2, b3]
    cases m <;> simp only [Path.add] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem path_append (l l' : List Sub) : (path (l ++ l')).p = (path l).p + (path l').p ∧
    (path (l ++ l')).r = (path l).r + (path l').r ∧
    (path (l ++ l')).M = (path l).M + (path l).p * (path l').r + (path l').M := by
  have e : path (l ++ l') = l'.foldl Path.add (path l) := List.foldl_append
  rw [e]; exact foldl_eq l' (path l)

theorem path_reverse (l : List Sub) : (path l.reverse).p = (path l).p ∧ (path l.reverse).r = (path l).r ∧
    (path l).M + (path l.reverse).M = (path l).p * (path l).r := by
  induction l with
  | nil => simp [path]
  | cons m l ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    obtain ⟨b1, b2, b3⟩ := path_append l.reverse [m]
    obtain ⟨c1, c2, c3⟩ := path_append [m] l
    rw [List.reverse_cons, b1, b2, b3]
    rw [show m :: l = [m] ++ l from rfl, c1, c2, c3, a1, a2]
    refine ⟨by ring, by ring, ?_⟩
    have e : (path [m]).M = 0 := by cases m <;> simp [path, Path.add]
    have e' : (path [m]).p * (path [m]).r = 0 := by cases m <;> simp [path, Path.add]
    rw [e]; linear_combination a3 - e'

/-- A palindromic word with drift arcs and kick arcs of sum `1` satisfies the second-order condition `M = 1/2`. -/
theorem half_of_palindrome {l : List Sub} (hl : l.reverse = l) (hp : (path l).p = 1) (hr : (path l).r = 1) :
    (path l).M = 1 / 2 := by
  have := (path_reverse l).2.2
  rw [hl, hp, hr] at this
  linarith

/-- The constant `α₂` of a word. -/
noncomputable def alpha (l : List Sub) : ℝ := (path l).IA / 2 - 1 / 6

/-- The constant `β₂` of a word. -/
noncomputable def beta (l : List Sub) : ℝ := (path l).IB / 2 - 1 / 6

/-! ### Expansion along a word -/

/-- The third-order coefficient of the energy. -/
noncomputable def Pair.w3 (s : Path) (z : X) : ℝ :=
  P.qAA z * (s.IA - s.p ^ 3 / 3) / 2 + P.qAB z * (s.p * s.r ^ 2 - s.p ^ 2 * s.r + s.IA - s.IB) / 2 +
    P.qBB z * (s.r ^ 3 / 3 - s.IB) / 2

/-- `Z h` is the state and `W h` the energy after a partial word with functionals `s`, started from `z`. -/
structure Jet (z : X) (s : Path) (Z : ℝ → X) (W : ℝ → ℝ) : Prop where
  lim : Tendsto Z (𝓝 0) (𝓝 z)
  jq : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, P.q (Z h) = P.q z + h * (s.p * P.qA z + s.r * P.qB z) +
    h ^ 2 * ((s.p ^ 2 * P.qAA z + 2 * s.p * s.r * P.qAB z + s.r ^ 2 * P.qBB z) / 2 + ε h)
  jA : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h,
    P.qA (Z h) = P.qA z + h * (s.p * P.qAA z + s.r * P.qAB z + ε h)
  jB : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h,
    P.qB (Z h) = P.qB z + h * (s.p * P.qAB z + s.r * P.qBB z + ε h)
  jW : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, W h = h * ((s.r - s.p) * P.q z) +
    h ^ 2 * (P.qA z * (s.M - s.p ^ 2 / 2) + P.qB z * (s.r ^ 2 / 2 - s.p * s.r + s.M)) + h ^ 3 * (P.w3 s z + ε h)

theorem lim_of {f : X → ℝ} (hf : Continuous f) {Z : ℝ → X} {z : X} (hZ : Tendsto Z (𝓝 0) (𝓝 z)) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, f (Z h) = f z + ε h := by
  refine ⟨fun h => f (Z h) - f z, ?_, fun h => by ring⟩
  have := ((hf.tendsto z).comp hZ).sub_const (f z)
  simpa using this

theorem lim_flow {Φ : ℝ → X → X} (hc : Continuous fun p : ℝ × X => Φ p.1 p.2) (h0 : ∀ z, Φ 0 z = z)
    {Z : ℝ → X} {z : X} (hZ : Tendsto Z (𝓝 0) (𝓝 z)) (a : ℝ) : Tendsto (fun h => Φ (h * a) (Z h)) (𝓝 0) (𝓝 z) := by
  have h1 : Tendsto (fun h : ℝ => h * a) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h * a) (𝓝 0) (𝓝 (0 * a)) := (by fun_prop : Continuous fun h : ℝ => h * a).tendsto 0
    rwa [zero_mul] at this
  have := (hc.tendsto (0, z)).comp (h1.prodMk_nhds hZ)
  simpa [h0, Function.comp_def] using this

/-- First-order expansion of `f` along a flow. -/
theorem first {Φ : ℝ → X → X} (hc : Continuous fun p : ℝ × X => Φ p.1 p.2) (h0 : ∀ z, Φ 0 z = z) {f f' : X → ℝ}
    (hd : ∀ z t, HasDerivAt (fun t => f (Φ t z)) (f' (Φ t z)) t) (hf' : Continuous f') {Z : ℝ → X} {z : X}
    (hZ : Tendsto Z (𝓝 0) (𝓝 z)) (a : ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h,
      f (Φ (h * a) (Z h)) = f (Z h) + h * a * f' (Z h) + h * ε h := by
  obtain ⟨ε, h1, h2⟩ := one_step 1 (fun i t z => match i with | 0 => f (Φ t z) | _ => f' (Φ t z)) z
    (fun i hi => by obtain rfl : i = 0 := by omega
                    exact hd) (hf'.comp hc).continuousAt hZ a
  refine ⟨ε, h1, fun h => ?_⟩
  have := h2 h
  simp only [sum_range_succ, sum_range_zero, h0, Nat.factorial] at this
  rw [this]; push_cast; ring

/-- Second-order expansion of `f` along a flow. -/
theorem second {Φ : ℝ → X → X} (hc : Continuous fun p : ℝ × X => Φ p.1 p.2) (h0 : ∀ z, Φ 0 z = z)
    {f f' f'' : X → ℝ} (hd : ∀ z t, HasDerivAt (fun t => f (Φ t z)) (f' (Φ t z)) t)
    (hd' : ∀ z t, HasDerivAt (fun t => f' (Φ t z)) (f'' (Φ t z)) t) (hf'' : Continuous f'') {Z : ℝ → X} {z : X}
    (hZ : Tendsto Z (𝓝 0) (𝓝 z)) (a : ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h,
      f (Φ (h * a) (Z h)) = f (Z h) + h * a * f' (Z h) + (h * a) ^ 2 / 2 * f'' (Z h) + h ^ 2 * ε h := by
  obtain ⟨ε, h1, h2⟩ := one_step 2 (fun i t z => match i with | 0 => f (Φ t z) | 1 => f' (Φ t z) | _ => f'' (Φ t z)) z
    (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact hd
      · exact hd') (hf''.comp hc).continuousAt hZ a
  refine ⟨ε, h1, fun h => ?_⟩
  have := h2 h
  simp only [sum_range_succ, sum_range_zero, h0, Nat.factorial] at this
  rw [this]; push_cast; ring

/-- Third-order expansion of the energy `G`, whose rate is `f`, along a flow. -/
theorem third {Φ : ℝ → X → X} (hc : Continuous fun p : ℝ × X => Φ p.1 p.2) (h0 : ∀ z, Φ 0 z = z)
    {G : ℝ → X → ℝ} (hG : ∀ z, G 0 z = 0) {f f' f'' : X → ℝ}
    (hd0 : ∀ z t, HasDerivAt (fun t => G t z) (f (Φ t z)) t)
    (hd : ∀ z t, HasDerivAt (fun t => f (Φ t z)) (f' (Φ t z)) t)
    (hd' : ∀ z t, HasDerivAt (fun t => f' (Φ t z)) (f'' (Φ t z)) t) (hf'' : Continuous f'') {Z : ℝ → X} {z : X}
    (hZ : Tendsto Z (𝓝 0) (𝓝 z)) (a : ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h,
      G (h * a) (Z h) = h * a * f (Z h) + (h * a) ^ 2 / 2 * f' (Z h) + (h * a) ^ 3 / 6 * f'' (Z h) + h ^ 3 * ε h := by
  obtain ⟨ε, h1, h2⟩ := one_step 3 (fun i t z => match i with
      | 0 => G t z | 1 => f (Φ t z) | 2 => f' (Φ t z) | _ => f'' (Φ t z)) z
    (fun i hi => by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact hd0
      · exact hd
      · exact hd') (hf''.comp hc).continuousAt hZ a
  refine ⟨ε, h1, fun h => ?_⟩
  have := h2 h
  simp only [sum_range_succ, sum_range_zero, h0, hG, Nat.factorial] at this
  rw [this]; push_cast; ring

theorem jet_drift {z : X} {s : Path} {Z : ℝ → X} {W : ℝ → ℝ} (hJ : Jet P z s Z W) (a : ℝ) :
    Jet P z (s.add (.drift a)) (fun h => P.act h (.drift a) (Z h)) (fun h => W h + P.en h (.drift a) (Z h)) := by
  obtain ⟨eq, tq, hq⟩ := hJ.jq
  obtain ⟨eA, tA, hA⟩ := hJ.jA
  obtain ⟨eB, tB, hB⟩ := hJ.jB
  obtain ⟨eW, tW, hW⟩ := hJ.jW
  obtain ⟨eAA, tAA, hAA⟩ := lim_of P.cAA hJ.lim
  obtain ⟨eAB, tAB, hAB⟩ := lim_of P.cAB hJ.lim
  obtain ⟨e1, t1, h1⟩ := second P.contA P.A0 P.Aq P.AqA P.cAA hJ.lim a
  obtain ⟨e2, t2, h2⟩ := first P.contA P.A0 P.AqA P.cAA hJ.lim a
  obtain ⟨e3, t3, h3⟩ := first P.contA P.A0 P.AqB P.cAB hJ.lim a
  obtain ⟨e4, t4, h4⟩ := third (f := fun z => -P.q z) (f' := fun z => -P.qA z) (f'' := fun z => -P.qAA z)
    P.contA P.A0 P.GA0 P.dGA (fun z t => (P.Aq z t).fun_neg) (fun z t => (P.AqA z t).fun_neg) P.cAA.neg hJ.lim a
  refine ⟨lim_flow P.contA P.A0 hJ.lim a, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h => eq h + a * eA h + a ^ 2 / 2 * eAA h + e1 h, ?_, fun h => ?_⟩
    · simpa using ((tq.add (tA.const_mul a)).add (tAA.const_mul (a ^ 2 / 2))).add t1
    · simp only [Pair.act, Path.add, h1 h, hq h, hA h, hAA h]; ring
  · refine ⟨fun h => eA h + a * eAA h + e2 h, ?_, fun h => ?_⟩
    · simpa using (tA.add (tAA.const_mul a)).add t2
    · simp only [Pair.act, Path.add, h2 h, hA h, hAA h]; ring
  · refine ⟨fun h => eB h + a * eAB h + e3 h, ?_, fun h => ?_⟩
    · simpa using (tB.add (tAB.const_mul a)).add t3
    · simp only [Pair.act, Path.add, h3 h, hB h, hAB h]; ring
  · refine ⟨fun h => eW h - a * eq h - a ^ 2 / 2 * eA h - a ^ 3 / 6 * eAA h + e4 h, ?_, fun h => ?_⟩
    · simpa using (((tW.sub (tq.const_mul a)).sub (tA.const_mul (a ^ 2 / 2))).sub (tAA.const_mul (a ^ 3 / 6))).add t4
    · simp only [Pair.en, Path.add, Pair.w3, h4 h, hW h, hq h, hA h, hAA h]; ring

theorem jet_kick {z : X} {s : Path} {Z : ℝ → X} {W : ℝ → ℝ} (hJ : Jet P z s Z W) (b : ℝ) :
    Jet P z (s.add (.kick b)) (fun h => P.act h (.kick b) (Z h)) (fun h => W h + P.en h (.kick b) (Z h)) := by
  obtain ⟨eq, tq, hq⟩ := hJ.jq
  obtain ⟨eA, tA, hA⟩ := hJ.jA
  obtain ⟨eB, tB, hB⟩ := hJ.jB
  obtain ⟨eW, tW, hW⟩ := hJ.jW
  obtain ⟨eBB, tBB, hBB⟩ := lim_of P.cBB hJ.lim
  obtain ⟨eAB, tAB, hAB⟩ := lim_of P.cAB hJ.lim
  obtain ⟨e1, t1, h1⟩ := second P.contB P.B0 P.Bq P.BqB P.cBB hJ.lim b
  obtain ⟨e2, t2, h2⟩ := first P.contB P.B0 P.BqA P.cAB hJ.lim b
  obtain ⟨e3, t3, h3⟩ := first P.contB P.B0 P.BqB P.cBB hJ.lim b
  obtain ⟨e4, t4, h4⟩ := third P.contB P.B0 P.GB0 P.dGB P.Bq P.BqB P.cBB hJ.lim b
  refine ⟨lim_flow P.contB P.B0 hJ.lim b, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h => eq h + b * eB h + b ^ 2 / 2 * eBB h + e1 h, ?_, fun h => ?_⟩
    · simpa using ((tq.add (tB.const_mul b)).add (tBB.const_mul (b ^ 2 / 2))).add t1
    · simp only [Pair.act, Path.add, h1 h, hq h, hB h, hBB h]; ring
  · refine ⟨fun h => eA h + b * eAB h + e2 h, ?_, fun h => ?_⟩
    · simpa using (tA.add (tAB.const_mul b)).add t2
    · simp only [Pair.act, Path.add, h2 h, hA h, hAB h]; ring
  · refine ⟨fun h => eB h + b * eBB h + e3 h, ?_, fun h => ?_⟩
    · simpa using (tB.add (tBB.const_mul b)).add t3
    · simp only [Pair.act, Path.add, h3 h, hB h, hBB h]; ring
  · refine ⟨fun h => eW h + b * eq h + b ^ 2 / 2 * eB h + b ^ 3 / 6 * eBB h + e4 h, ?_, fun h => ?_⟩
    · simpa using (((tW.add (tq.const_mul b)).add (tB.const_mul (b ^ 2 / 2))).add (tBB.const_mul (b ^ 3 / 6))).add t4
    · simp only [Pair.en, Path.add, Pair.w3, h4 h, hW h, hq h, hB h, hBB h]; ring

theorem jet_foldl (l : List Sub) : ∀ {z : X} {s : Path} {Z : ℝ → X} {W : ℝ → ℝ}, Jet P z s Z W →
    Jet P z (l.foldl Path.add s) (fun h => P.run h l (Z h)) (fun h => W h + P.eng h l (Z h)) := by
  induction l with
  | nil => intro z s Z W hJ; simpa [Pair.run, Pair.eng] using hJ
  | cons m l ih =>
    intro z s Z W hJ
    have h1 : Jet P z (s.add m) (fun h => P.act h m (Z h)) (fun h => W h + P.en h m (Z h)) := by
      cases m with
      | drift a => exact jet_drift P hJ a
      | kick b => exact jet_kick P hJ b
    have h2 := ih h1
    simp only [Pair.run, Pair.eng, List.foldl_cons, ← add_assoc]
    exact h2

/-- The expansion of `q`, `A q`, `B q` and the energy along a word, at a fixed start. -/
theorem jet_word (l : List Sub) (z : X) : Jet P z (path l) (fun h => P.run h l z) (fun h => P.eng h l z) := by
  have h0 : Jet P z ⟨0, 0, 0, 0, 0⟩ (fun _ => z) (fun _ => 0) :=
    ⟨tendsto_const_nhds, ⟨fun _ => 0, tendsto_const_nhds, fun h => by simp⟩,
      ⟨fun _ => 0, tendsto_const_nhds, fun h => by simp⟩, ⟨fun _ => 0, tendsto_const_nhds, fun h => by simp⟩,
      ⟨fun _ => 0, tendsto_const_nhds, fun h => by simp [Pair.w3]⟩⟩
  simpa [path] using jet_foldl P l h0

/-- The energy error of a step with arcs of sum `1` and `M = 1/2` is `h³ F₃ + o(h³)` with
`F₃ = α₂ A A q + (α₂ - β₂) A B q - β₂ B B q`. -/
theorem energy_o {l : List Sub} (hp : (path l).p = 1) (hr : (path l).r = 1) (hM : (path l).M = 1 / 2) (z : X) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, P.eng h l z =
      h ^ 3 * (alpha l * P.qAA z + (alpha l - beta l) * P.qAB z - beta l * P.qBB z + ε h) := by
  obtain ⟨ε, t, e⟩ := (jet_word P l z).jW
  refine ⟨ε, t, fun h => ?_⟩
  rw [e h, Pair.w3, hp, hr, hM, alpha, beta]; ring

/-- `prop:palindromic`, third order: the defect of `exp (-h² φ) ρ₀` is `o(h³)` at every point. -/
theorem defect_o {l : List Sub} (hp : (path l).p = 1) (hr : (path l).r = 1) (hM : (path l).M = 1 / 2) (z : X) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, P.dfc (alpha l) (beta l) l h z = h ^ 3 * ε h := by
  obtain ⟨e0, t0, h0⟩ := energy_o P hp hr hM z
  obtain ⟨eA, tA, hA⟩ := (jet_word P l z).jA
  obtain ⟨eB, tB, hB⟩ := (jet_word P l z).jB
  refine ⟨fun h => e0 h - alpha l * eA h + beta l * eB h, ?_, fun h => ?_⟩
  · simpa using (t0.sub (tA.const_mul (alpha l))).add (tB.const_mul (beta l))
  · simp only [Pair.dfc, Pair.phi, h0 h, hA h, hB h, hp, hr]; ring

/-- The two schemes of the paper, with their constants. -/
theorem path_DKD : path (DKD 1) = ⟨1, 1, 1 / 2, 1 / 4, 1 / 2⟩ := by
  ext <;> norm_num [path, DKD, Path.add]

theorem path_KDK : path (KDK 1) = ⟨1, 1, 1 / 2, 1 / 2, 1 / 4⟩ := by
  ext <;> norm_num [path, KDK, Path.add]

theorem const_DKD : alpha (DKD 1) = -(1 / 24) ∧ beta (DKD 1) = 1 / 12 := by
  rw [alpha, beta, path_DKD]; norm_num

theorem const_KDK : alpha (KDK 1) = 1 / 12 ∧ beta (KDK 1) = -(1 / 24) := by
  rw [alpha, beta, path_KDK]; norm_num

end RTS.ShadowWord
