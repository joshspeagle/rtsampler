import RTS.Bias.Shadow.FlowCompositionsThirdOrder

/-!
# The brackets of a palindromic composition (paper: `lem:splitting`, `prop:palindromic`)

`A` and `B` are two flows, `Φ_h` is the composition of the arcs `h a` of a word of drifts and kicks, and `φ` is the flow of the
sum of the two fields. For a function `f` with three continuous derivatives along the flows, `word_third` expands `f ∘ Φ_h` to
third order, and `local_error` shows for a palindromic word with drift arcs and kick arcs of sum `1` that
`f(Φ_h z) - f(φ_h z) = h³ (α₂ [A, [A, B]] f + β₂ [B, [B, A]] f)(z) + o(h³)`.
The coefficients come from the expansion itself, and the Baker-Campbell-Hausdorff formula is not used.
-/

open Set Filter Topology Finset
open RTS.ShadowTaylor RTS.Sampler RTS.ShadowWord

namespace RTS.BracketSplit

variable {X : Type*} [TopologicalSpace X]

/-- `F []` is a function and `F (a :: w)` the derivative of `F w` along the flow `a`, where `true` stands for `A` and `false`
for `B`. The derivatives up to order three exist and are continuous. -/
structure Tower (A B : ℝ → X → X) (F : List Bool → X → ℝ) : Prop where
  contA : Continuous fun p : ℝ × X => A p.1 p.2
  contB : Continuous fun p : ℝ × X => B p.1 p.2
  A0 : ∀ z, A 0 z = z
  B0 : ∀ z, B 0 z = z
  cont : ∀ w, w.length ≤ 3 → Continuous (F w)
  dA : ∀ w, w.length < 3 → ∀ z t, HasDerivAt (fun t => F w (A t z)) (F (true :: w) (A t z)) t
  dB : ∀ w, w.length < 3 → ∀ z t, HasDerivAt (fun t => F w (B t z)) (F (false :: w) (B t z)) t

/-- The composition of the arcs `h a` of a word. The first sub-move of the list acts first. -/
def go (A B : ℝ → X → X) (h : ℝ) : List Sub → X → X
  | [], z => z
  | .drift a :: l, z => go A B h l (A (h * a) z)
  | .kick a :: l, z => go A B h l (B (h * a) z)

/-- Third-order expansion of `f` along a flow. -/
theorem cubic {Φ : ℝ → X → X} (hc : Continuous fun p : ℝ × X => Φ p.1 p.2) (h0 : ∀ z, Φ 0 z = z)
    {f f1 f2 f3 : X → ℝ} (d0 : ∀ z t, HasDerivAt (fun t => f (Φ t z)) (f1 (Φ t z)) t)
    (d1 : ∀ z t, HasDerivAt (fun t => f1 (Φ t z)) (f2 (Φ t z)) t)
    (d2 : ∀ z t, HasDerivAt (fun t => f2 (Φ t z)) (f3 (Φ t z)) t) (hf : Continuous f3) {Z : ℝ → X} {z : X}
    (hZ : Tendsto Z (𝓝 0) (𝓝 z)) (a : ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, f (Φ (h * a) (Z h)) =
      f (Z h) + h * a * f1 (Z h) + (h * a) ^ 2 / 2 * f2 (Z h) + (h * a) ^ 3 / 6 * f3 (Z h) + h ^ 3 * ε h := by
  obtain ⟨ε, h1, h2⟩ := third (G := fun t z => f (Φ t z) - f z) hc h0 (fun z => by simp [h0])
    (fun z t => (d0 z t).sub_const (f z)) d1 d2 hf hZ a
  exact ⟨ε, h1, fun h => by linear_combination h2 h⟩

variable {A B : ℝ → X → X} (F : List Bool → X → ℝ)

/-- The third-order coefficient along a word with the path functionals `s`. The first flow that acts is the leftmost
operator. -/
noncomputable def c3 (s : ShadowWord.Path) (z : X) : ℝ :=
  s.p ^ 3 / 6 * F [true, true, true] z + s.IA / 2 * F [true, true, false] z + (s.p * s.M - s.IA) * F [true, false, true] z +
    (s.p ^ 2 * s.r - 2 * s.p * s.M + s.IA) / 2 * F [false, true, true] z +
    (2 * s.r * s.M - s.p * s.r ^ 2 + s.IB) / 2 * F [true, false, false] z +
    (s.r * (s.p * s.r - s.M) - s.IB) * F [false, true, false] z + s.IB / 2 * F [false, false, true] z +
    s.r ^ 3 / 6 * F [false, false, false] z

/-- The second-order coefficient. -/
noncomputable def c2 (w : List Bool) (s : ShadowWord.Path) (z : X) : ℝ :=
  s.p ^ 2 / 2 * F (true :: true :: w) z + s.M * F (true :: false :: w) z + (s.p * s.r - s.M) * F (false :: true :: w) z +
    s.r ^ 2 / 2 * F (false :: false :: w) z

/-- `Z h` is the state after a partial word with functionals `s`, started from `z`. -/
structure FJet (z : X) (s : ShadowWord.Path) (Z : ℝ → X) : Prop where
  lim : Tendsto Z (𝓝 0) (𝓝 z)
  j0 : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, F [] (Z h) =
    F [] z + h * (s.p * F [true] z + s.r * F [false] z) + h ^ 2 * c2 F [] s z + h ^ 3 * (c3 F s z + ε h)
  j1 : ∀ a, ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, F [a] (Z h) =
    F [a] z + h * (s.p * F [true, a] z + s.r * F [false, a] z) + h ^ 2 * (c2 F [a] s z + ε h)
  j2 : ∀ a b, ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, F [a, b] (Z h) =
    F [a, b] z + h * (s.p * F [true, a, b] z + s.r * F [false, a, b] z + ε h)

variable {F}

theorem fjet_drift (T : Tower A B F) {z : X} {s : ShadowWord.Path} {Z : ℝ → X} (hJ : FJet F z s Z) (a : ℝ) :
    FJet F z (s.add (.drift a)) fun h => A (h * a) (Z h) := by
  obtain ⟨e0, t0, h0⟩ := hJ.j0
  obtain ⟨eA, tA, hA⟩ := hJ.j1 true
  obtain ⟨eAA, tAA, hAA⟩ := hJ.j2 true true
  obtain ⟨e3, t3, h3⟩ := lim_of (T.cont [true, true, true] (by simp)) hJ.lim
  refine ⟨lim_flow T.contA T.A0 hJ.lim a, ?_, fun b => ?_, fun b b' => ?_⟩
  · obtain ⟨ε, t, e⟩ := cubic T.contA T.A0 (T.dA [] (by simp)) (T.dA [true] (by simp)) (T.dA [true, true] (by simp))
      (T.cont [true, true, true] (by simp)) hJ.lim a
    refine ⟨fun h => e0 h + a * eA h + a ^ 2 / 2 * eAA h + a ^ 3 / 6 * e3 h + ε h, ?_, fun h => ?_⟩
    · simpa using (((t0.add (tA.const_mul a)).add (tAA.const_mul (a ^ 2 / 2))).add (t3.const_mul (a ^ 3 / 6))).add t
    · simp only [ShadowWord.Path.add, e h, h0 h, hA h, hAA h, h3 h, c2, c3]; ring
  · obtain ⟨eb, tb, hb⟩ := hJ.j1 b
    obtain ⟨ec, tc, hc⟩ := hJ.j2 true b
    obtain ⟨ed, td, hd⟩ := lim_of (T.cont [true, true, b] (by simp)) hJ.lim
    obtain ⟨ε, t, e⟩ := second T.contA T.A0 (T.dA [b] (by simp)) (T.dA [true, b] (by simp))
      (T.cont [true, true, b] (by simp)) hJ.lim a
    refine ⟨fun h => eb h + a * ec h + a ^ 2 / 2 * ed h + ε h, ?_, fun h => ?_⟩
    · simpa using ((tb.add (tc.const_mul a)).add (td.const_mul (a ^ 2 / 2))).add t
    · simp only [ShadowWord.Path.add, e h, hb h, hc h, hd h, c2]; ring
  · obtain ⟨eb, tb, hb⟩ := hJ.j2 b b'
    obtain ⟨ed, td, hd⟩ := lim_of (T.cont [true, b, b'] (by simp)) hJ.lim
    obtain ⟨ε, t, e⟩ := first T.contA T.A0 (T.dA [b, b'] (by simp)) (T.cont [true, b, b'] (by simp)) hJ.lim a
    refine ⟨fun h => eb h + a * ed h + ε h, ?_, fun h => ?_⟩
    · simpa using (tb.add (td.const_mul a)).add t
    · simp only [ShadowWord.Path.add, e h, hb h, hd h]; ring

theorem fjet_kick (T : Tower A B F) {z : X} {s : ShadowWord.Path} {Z : ℝ → X} (hJ : FJet F z s Z) (a : ℝ) :
    FJet F z (s.add (.kick a)) fun h => B (h * a) (Z h) := by
  obtain ⟨e0, t0, h0⟩ := hJ.j0
  obtain ⟨eA, tA, hA⟩ := hJ.j1 false
  obtain ⟨eAA, tAA, hAA⟩ := hJ.j2 false false
  obtain ⟨e3, t3, h3⟩ := lim_of (T.cont [false, false, false] (by simp)) hJ.lim
  refine ⟨lim_flow T.contB T.B0 hJ.lim a, ?_, fun b => ?_, fun b b' => ?_⟩
  · obtain ⟨ε, t, e⟩ := cubic T.contB T.B0 (T.dB [] (by simp)) (T.dB [false] (by simp)) (T.dB [false, false] (by simp))
      (T.cont [false, false, false] (by simp)) hJ.lim a
    refine ⟨fun h => e0 h + a * eA h + a ^ 2 / 2 * eAA h + a ^ 3 / 6 * e3 h + ε h, ?_, fun h => ?_⟩
    · simpa using (((t0.add (tA.const_mul a)).add (tAA.const_mul (a ^ 2 / 2))).add (t3.const_mul (a ^ 3 / 6))).add t
    · simp only [ShadowWord.Path.add, e h, h0 h, hA h, hAA h, h3 h, c2, c3]; ring
  · obtain ⟨eb, tb, hb⟩ := hJ.j1 b
    obtain ⟨ec, tc, hc⟩ := hJ.j2 false b
    obtain ⟨ed, td, hd⟩ := lim_of (T.cont [false, false, b] (by simp)) hJ.lim
    obtain ⟨ε, t, e⟩ := second T.contB T.B0 (T.dB [b] (by simp)) (T.dB [false, b] (by simp))
      (T.cont [false, false, b] (by simp)) hJ.lim a
    refine ⟨fun h => eb h + a * ec h + a ^ 2 / 2 * ed h + ε h, ?_, fun h => ?_⟩
    · simpa using ((tb.add (tc.const_mul a)).add (td.const_mul (a ^ 2 / 2))).add t
    · simp only [ShadowWord.Path.add, e h, hb h, hc h, hd h, c2]; ring
  · obtain ⟨eb, tb, hb⟩ := hJ.j2 b b'
    obtain ⟨ed, td, hd⟩ := lim_of (T.cont [false, b, b'] (by simp)) hJ.lim
    obtain ⟨ε, t, e⟩ := first T.contB T.B0 (T.dB [b, b'] (by simp)) (T.cont [false, b, b'] (by simp)) hJ.lim a
    refine ⟨fun h => eb h + a * ed h + ε h, ?_, fun h => ?_⟩
    · simpa using (tb.add (td.const_mul a)).add t
    · simp only [ShadowWord.Path.add, e h, hb h, hd h]; ring

theorem fjet_foldl (T : Tower A B F) (l : List Sub) : ∀ {z : X} {s : ShadowWord.Path} {Z : ℝ → X}, FJet F z s Z →
    FJet F z (l.foldl ShadowWord.Path.add s) fun h => go A B h l (Z h) := by
  induction l with
  | nil => exact fun hJ => hJ
  | cons m l ih =>
    intro z s Z hJ
    cases m with
    | drift a => exact ih (fjet_drift T hJ a)
    | kick b => exact ih (fjet_kick T hJ b)

/-- The expansion of `f ∘ Φ_h` to third order for every word. -/
theorem word_third (T : Tower A B F) (l : List Sub) (z : X) : FJet F z (path l) fun h => go A B h l z := by
  refine fjet_foldl T l (Z := fun _ => z) ⟨tendsto_const_nhds, ⟨fun _ => 0, tendsto_const_nhds, fun h => ?_⟩,
    fun a => ⟨fun _ => 0, tendsto_const_nhds, fun h => ?_⟩, fun a b => ⟨fun _ => 0, tendsto_const_nhds, fun h => ?_⟩⟩
  · simp only [c2, c3]; ring
  · simp only [c2]; ring
  · ring

/-- `φ` is the flow of the sum of the two fields on the functions of the tower. -/
structure SumFlow (φ : ℝ → X → X) (F : List Bool → X → ℝ) : Prop where
  cont : Continuous fun p : ℝ × X => φ p.1 p.2
  zero : ∀ z, φ 0 z = z
  deriv : ∀ w : List Bool, w.length < 3 → ∀ z t,
    HasDerivAt (fun t => F w (φ t z)) (F (true :: w) (φ t z) + F (false :: w) (φ t z)) t

/-- `f(φ_h z) = ∑_{k ≤ 3} (h^k / k!) (A + B)^k f(z) + o(h³)`. -/
theorem sum_third (T : Tower A B F) {φ : ℝ → X → X} (hφ : SumFlow φ F) (z : X) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h, F [] (φ h z) = F [] z + h * (F [true] z + F [false] z) +
      h ^ 2 / 2 * (F [true, true] z + F [false, true] z + (F [true, false] z + F [false, false] z)) +
      h ^ 3 / 6 * (F [true, true, true] z + F [false, true, true] z + (F [true, false, true] z + F [false, false, true] z) +
        (F [true, true, false] z + F [false, true, false] z + (F [true, false, false] z + F [false, false, false] z))) +
      h ^ 3 * ε h := by
  obtain ⟨ε, t, e⟩ := cubic (Z := fun _ => z) (f1 := fun z => F [true] z + F [false] z)
    (f2 := fun z => F [true, true] z + F [false, true] z + (F [true, false] z + F [false, false] z))
    (f3 := fun z => F [true, true, true] z + F [false, true, true] z + (F [true, false, true] z + F [false, false, true] z) +
      (F [true, true, false] z + F [false, true, false] z + (F [true, false, false] z + F [false, false, false] z)))
    hφ.cont hφ.zero (hφ.deriv [] (by simp))
    (fun z t => (hφ.deriv [true] (by simp) z t).fun_add (hφ.deriv [false] (by simp) z t))
    (fun z t => ((hφ.deriv [true, true] (by simp) z t).fun_add (hφ.deriv [false, true] (by simp) z t)).fun_add
      ((hφ.deriv [true, false] (by simp) z t).fun_add (hφ.deriv [false, false] (by simp) z t)))
    ((((T.cont [true, true, true] (by simp)).add (T.cont [false, true, true] (by simp))).add
      ((T.cont [true, false, true] (by simp)).add (T.cont [false, false, true] (by simp)))).add
      (((T.cont [true, true, false] (by simp)).add (T.cont [false, true, false] (by simp))).add
      ((T.cont [true, false, false] (by simp)).add (T.cont [false, false, false] (by simp)))))
    (tendsto_const_nhds (x := z)) 1
  refine ⟨ε, t, fun h => ?_⟩
  have := e h
  rw [mul_one] at this
  rw [this]

/-- `[A, [A, B]] f = A A B f - 2 A B A f + B A A f`. -/
def brA (F : List Bool → X → ℝ) (z : X) : ℝ :=
  F [true, true, false] z - 2 * F [true, false, true] z + F [false, true, true] z

/-- `[B, [B, A]] f = B B A f - 2 B A B f + A B B f`. -/
def brB (F : List Bool → X → ℝ) (z : X) : ℝ :=
  F [false, false, true] z - 2 * F [false, true, false] z + F [true, false, false] z

/-- `lem:splitting`, `prop:palindromic`: for a palindromic word with drift arcs and kick arcs of sum `1`, the local error of the
composition relative to the flow of `A + B` is `h³ (α₂ [A, [A, B]] + β₂ [B, [B, A]]) f + o(h³)`. -/
theorem local_error (T : Tower A B F) {φ : ℝ → X → X} (hφ : SumFlow φ F) {l : List Sub} (hl : l.reverse = l)
    (hp : (path l).p = 1) (hr : (path l).r = 1) (z : X) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h,
      F [] (go A B h l z) - F [] (φ h z) = h ^ 3 * (alpha l * brA F z + beta l * brB F z + ε h) := by
  obtain ⟨e1, t1, h1⟩ := (word_third T l z).j0
  obtain ⟨e2, t2, h2⟩ := sum_third T hφ z
  refine ⟨fun h => e1 h - e2 h, by simpa using t1.sub t2, fun h => ?_⟩
  rw [h1 h, h2 h, c2, c3, hp, hr, half_of_palindrome hl hp hr, brA, brB, alpha, beta]
  ring

end RTS.BracketSplit
