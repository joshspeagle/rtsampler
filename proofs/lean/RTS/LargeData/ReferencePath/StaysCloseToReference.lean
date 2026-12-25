import RTS.LargeData.ReferencePath.FourthMomentsRun
import RTS.LargeData.ReferencePath.PairOneStep

/-!
# The chain stays close to its reference chain (paper: `thm:large-data`)

Both chains start at the same point and use the same batches and refresh vectors. Over `T / e ^ 2` steps, the mean squares of the differences of the midpoints (in units
of `e`) and of the velocities stay below `M e ^ 2` (`rate`). The number `M` depends on the constants `C` and `α` of the comparison, on `T`, on the fourth moments of the start and on
the dimension.

* `Ph_cont`, `Ph_start`, `dd_le`: the distance `Ph` is continuous, small at a common start, and it bounds the distance of the midpoints;
* `rate`: the iteration. `BigPairStep.Ph_step` gives the bound of `Ph`, and then `BigPairStep.vel_step` the one of the velocities. The moments come from `BigMom.moments`;
* `close`: the same with the weaker bound `M √e`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigPath

open GrowRuns BigDefs BigCorr BigPairVel BigPairStep
open ChainStep (mid)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section facts

variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α Λ : ℝ}

theorem Ph_cont (N : Cmp p H s n K m q₀ h c σ e C α) : Continuous (Ph p K m q₀ h c e Λ) := by
  unfold Ph ww
  have h1 := (P1_cont N).comp (continuous_fst (X := E × E) (Y := E × E))
  have h2 := (P0_cont (p := p) (K := K) (m := m) (q₀ := q₀) (h := h) (c := c) (e := e)).comp (continuous_snd (X := E × E) (Y := E × E))
  exact ((h1.sub h2).norm.pow 2).add (by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem dd_cont : Continuous (dd h e : (E × E) × (E × E) → ℝ) := by unfold dd mid; fun_prop

omit [FiniteDimensional ℝ E] in
theorem rr_cont : Continuous (rr m h e : (E × E) × (E × E) → ℝ) := by unfold rr mid; fun_prop

omit [FiniteDimensional ℝ E] in
theorem ww_cont : Continuous (ww : (E × E) × (E × E) → ℝ) := by unfold ww; fun_prop

theorem Ph_nonneg (Λ0 : 0 ≤ Λ) (q : (E × E) × (E × E)) : 0 ≤ Ph p K m q₀ h c e Λ q := by unfold Ph ww; positivity

/-- **The distance of the midpoints** is bounded by `Ph` and by the velocity of the reference chain. -/
theorem dd_le (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (Λ1 : 1 ≤ Λ) (q : (E × E) × (E × E)) :
    dd h e q ^ 2 ≤ 18 * C ^ 4 * (Ph p K m q₀ h c e Λ q + e ^ 2 * ‖q.2.2‖ ^ 2) := by
  have k := dist_le N hα q.1 q.2
  have C4 : 1 ≤ C ^ 4 := one_le_pow₀ N.C1
  have w0 : 0 ≤ e ^ 2 * ww q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have w1 := mul_le_mul_of_nonneg_right Λ1 w0
  obtain ⟨X, hX⟩ : ∃ X, X = ‖P1 p K m h c e q.1 - P0 p K m q₀ h c e q.2‖ ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have v0 : 0 ≤ e ^ 2 * ‖q.2.2‖ ^ 2 := by positivity
  rw [Ph, ← hX]
  rw [← hX] at k
  have h1 := mul_le_mul_of_nonneg_right C4 X0
  have h2 := mul_le_mul_of_nonneg_left w1 (show 0 ≤ C ^ 4 by positivity)
  have h3 : 0 ≤ C ^ 4 * (e ^ 2 * ‖q.2.2‖ ^ 2) := by positivity
  have h4 : 0 ≤ C ^ 4 * (e ^ 2 * ww q) := by positivity
  have h5 : 0 ≤ C ^ 4 * X := by positivity
  refine k.trans ?_
  change 2 * X + 16 * C ^ 4 * e ^ 2 * (ww q + ‖q.2.2‖ ^ 2) ≤ _
  linarith

/-- **A common start.** The two corrected positions of one state differ by `O(e |v|)`. -/
theorem Ph_start (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (z : E × E) : Ph p K m q₀ h c e Λ (z, z) ≤ 4 * C ^ 4 * e ^ 2 * ‖z.2‖ ^ 2 := by
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := N.e0
  obtain ⟨g0, g1⟩ := gs_le N
  have psi : ∀ x v, ‖Psi p K c x v‖ ≤ C * ‖v‖ := fun x v => (Psi_le N x v).trans (by rw [div_le_iff₀ N.α0]; nlinarith [norm_nonneg v])
  have k : P1 p K m h c e z - P0 p K m q₀ h c e z = gs h c e • (Psi p K c (mid h z) z.2 - Psi p K c q₀ z.2) := by simp only [P1, P0]; module
  have b : ‖P1 p K m h c e z - P0 p K m q₀ h c e z‖ ≤ 2 * C ^ 2 * e * ‖z.2‖ := by
    rw [k, norm_smul, norm_eq_abs, abs_of_pos g0]
    calc _ ≤ C * e * (C * ‖z.2‖ + C * ‖z.2‖) := mul_le_mul g1 ((norm_sub_le _ _).trans (add_le_add (psi _ _) (psi _ _))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  simp only [Ph, ww, sub_self, norm_zero]
  calc _ ≤ (2 * C ^ 2 * e * ‖z.2‖) ^ 2 + Λ * e ^ 2 * 0 ^ 2 := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- The sizes in terms of the moments. -/
theorem rr_le (q : (E × E) × (E × E)) : rr m h e q ^ 2 ≤ 4 * 1 + 4 * ((‖mid h q.2 - m‖ / e) ^ 4 + ‖q.2.2‖ ^ 4 + ‖q.1.2‖ ^ 4) := by
  unfold rr
  generalize ‖mid h q.2 - m‖ / e = x
  nlinarith [sq_nonneg (1 - x ^ 2), sq_nonneg (1 - ‖q.1.2‖ ^ 2), sq_nonneg (1 - ‖q.2.2‖ ^ 2), sq_nonneg (x ^ 2 - ‖q.1.2‖ ^ 2), sq_nonneg (x ^ 2 - ‖q.2.2‖ ^ 2),
    sq_nonneg (‖q.1.2‖ ^ 2 - ‖q.2.2‖ ^ 2)]

end facts

/-- The mean of a function that is at most a combination of two functions. -/
theorem lin2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g k : Ω → ℝ} {a b x y : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (g0 : ∀ o, 0 ≤ g o) (k0 : ∀ o, 0 ≤ k o)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (mg : Measurable g) (hf : ∀ o, f o ≤ a * g o + b * k o) (hg : ∫⁻ o, ENNReal.ofReal (g o) ∂P ≤ ENNReal.ofReal x)
    (hk : ∫⁻ o, ENNReal.ofReal (k o) ∂P ≤ ENNReal.ofReal y) : ∫⁻ o, ENNReal.ofReal (f o) ∂P ≤ ENNReal.ofReal (a * x + b * y) := by
  calc ∫⁻ o, ENNReal.ofReal (f o) ∂P ≤ ∫⁻ o, (ENNReal.ofReal a * ENNReal.ofReal (g o) + ENNReal.ofReal b * ENNReal.ofReal (k o)) ∂P :=
        lintegral_mono fun o => (ENNReal.ofReal_le_ofReal (hf o)).trans (by
          rw [ENNReal.ofReal_add (mul_nonneg a0 (g0 o)) (mul_nonneg b0 (k0 o)), ENNReal.ofReal_mul a0, ENNReal.ofReal_mul b0])
    _ = ENNReal.ofReal a * ∫⁻ o, ENNReal.ofReal (g o) ∂P + ENNReal.ofReal b * ∫⁻ o, ENNReal.ofReal (k o) ∂P := by
        rw [lintegral_add_left (mg.ennreal_ofReal.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal x + ENNReal.ofReal b * ENNReal.ofReal y := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul b0, ← ENNReal.ofReal_add (mul_nonneg a0 x0) (mul_nonneg b0 y0)]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The chain stays close to its reference chain.** Both start at the same point, whose law is `μ`, and use the same batches and the same refresh vectors. For `k ≤ T / e ^ 2`
steps the mean squares of the difference of the midpoints, in units of `e`, and of the difference of the velocities are at most `M e ^ 2`. The number `M` is fixed before the
chain, the scores and the number `e`. -/
theorem rate {C α T C₀ : ℝ} (α0 : 0 < α) : ∃ M, 0 ≤ M ∧ ∀ {B : Type u} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α →
    ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, k * e ^ 2 ≤ T →
    ∫⁻ o, ENNReal.ofReal ((‖mid h (run (F1 s n K h c σ) o.1 o.2 k) - mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k)‖ / e) ^ 2 +
      ‖(run (F1 s n K h c σ) o.1 o.2 k).2 - (run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 2) ∂paths μ ν ≤ ENNReal.ofReal (M * e ^ 2) := by
  by_cases ok : 1 ≤ C ∧ α ≤ 1
  swap
  · exact ⟨0, le_rfl, fun N => absurd ⟨N.C1, N.α1⟩ ok⟩
  obtain ⟨C1, α1⟩ := ok
  obtain ⟨M₁, M₁0, mom⟩ := BigMom.moments.{u} (E := E) (C := C) (T := T) (C₀ := C₀) α0
  obtain ⟨C', hC'⟩ : ∃ C', C' = C / α := ⟨_, rfl⟩
  have CC : C ≤ C' := by rw [hC', le_div_iff₀ α0]; nlinarith
  have hα : 1 ≤ C' * α := by rw [hC', div_mul_cancel₀ _ α0.ne']; exact C1
  have C1' : 1 ≤ C' := C1.trans CC
  have C0' : 0 ≤ C' := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 + (Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2) := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by
    have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2) := by positivity
    linarith
  obtain ⟨-, a2, a3⟩ := consts C1' G1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = wt C' G := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ c5, c5 = c₅ C' G := ⟨_, rfl⟩
  rw [← hΛ] at a2
  rw [← hc5] at a3
  obtain ⟨T', hT'⟩ : ∃ T', T' = max T 0 := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = max C₀ 0 := ⟨_, rfl⟩
  have T0 : 0 ≤ T' := by rw [hT']; exact le_max_right _ _
  have D0 : 0 ≤ D₀ := by rw [hD₀]; exact le_max_right _ _
  obtain ⟨MR, hMR⟩ : ∃ MR, MR = 4 * 1 + 4 * M₁ := ⟨_, rfl⟩
  have MR0 : 0 ≤ MR := by rw [hMR]; positivity
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = exp (c5 * T') * (4 * C' ^ 4 * (1 + D₀) + T' * c5 * MR) := ⟨_, rfl⟩
  have M₂0 : 0 ≤ M₂ := by rw [hM₂]; positivity
  obtain ⟨M₃, hM₃⟩ : ∃ M₃, M₃ = 18 * C' ^ 4 * (M₂ + MR) := ⟨_, rfl⟩
  have M₃0 : 0 ≤ M₃ := by rw [hM₃]; positivity
  obtain ⟨M₄, hM₄⟩ : ∃ M₄, M₄ = 500 * C' ^ 5 * (M₃ + MR) / (α / 2) := ⟨_, rfl⟩
  have M₄0 : 0 ≤ M₄ := by rw [hM₄]; positivity
  refine ⟨M₃ + M₄, by positivity, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e N ν _ hν μ _ hμ k hk
  have N' := mono N CC
  have e0 := N.e0
  have mF := F1_meas N
  have mF' := F0_meas (H := H) (n := n) (K := K) (m := m) (q₀ := q₀) (h := h) (c := c) (σ := σ)
  have ms : ∀ j, Measurable fun o : (E × E) × (ℕ → B × E) => (run (F1 s n K h c σ) o.1 o.2 j, run (F0 H n K m q₀ h c σ) o.1 o.2 j) := fun j =>
    (BigIter.run_meas2 mF measurable_id j).prodMk (BigIter.run_meas2 mF' measurable_id j)
  have mR : Measurable fun q : (E × E) × (E × E) => rr m h e q ^ 2 := (rr_cont.pow 2).measurable
  have mD : Measurable fun q : (E × E) × (E × E) => dd h e q ^ 2 := (dd_cont.pow 2).measurable
  have mP : Measurable (Ph p K m q₀ h c e Λ) := (Ph_cont N).measurable
  have mono' : ∀ {i j : ℕ}, i ≤ j → (j : ℝ) * e ^ 2 ≤ T → (i : ℝ) * e ^ 2 ≤ T := fun ij hj => le_trans (by gcongr) hj
  -- the sizes
  have hR : ∀ j : ℕ, (j : ℝ) * e ^ 2 ≤ T →
      ∫⁻ o, ENNReal.ofReal (rr m h e (run (F1 s n K h c σ) o.1 o.2 j, run (F0 H n K m q₀ h c σ) o.1 o.2 j) ^ 2) ∂paths μ ν ≤ ENNReal.ofReal MR := fun j hj => by
    rw [hMR]
    exact lin2 (by norm_num) (by norm_num) (fun _ => zero_le_one) (fun _ => by positivity) zero_le_one M₁0 measurable_const (fun o => rr_le _) (by simp)
      (mom N ν hν μ hμ j hj)
  -- the corrected positions
  have hP : ∀ j : ℕ, (j : ℝ) * e ^ 2 ≤ T →
      ∫⁻ o, ENNReal.ofReal (Ph p K m q₀ h c e Λ (run (F1 s n K h c σ) o.1 o.2 j, run (F0 H n K m q₀ h c σ) o.1 o.2 j)) ∂paths μ ν ≤ ENNReal.ofReal (M₂ * e ^ 2) := fun j hj => by
    have start : ∫⁻ z, ENNReal.ofReal (Ph p K m q₀ h c e Λ (z, z)) ∂μ ≤ ENNReal.ofReal (4 * C' ^ 4 * e ^ 2 * 1 + 4 * C' ^ 4 * e ^ 2 * D₀) := by
      refine lin2 (g := fun _ => 1) (k := fun z => (‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) (by positivity) (by positivity) (fun _ => zero_le_one) (fun _ => by positivity)
        zero_le_one D0 measurable_const (fun z => ?_) (by simp) (hμ.trans (ENNReal.ofReal_le_ofReal (by rw [hD₀]; exact le_max_left _ _)))
      have h1 := Ph_start (Λ := Λ) N' hα z
      have h2 : ‖z.2‖ ^ 2 ≤ 1 + ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) := by
        have : 0 ≤ (‖mid h z - m‖ / e) ^ 4 := by positivity
        nlinarith [sq_nonneg (‖z.2‖ ^ 2 - 1)]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * C' ^ 4 * e ^ 2 by positivity)
      linarith
    have it := BigIter.iter (ρ := ν.prod (stdGaussian E)) mF mF' (μ := μ) mP mR (fun q => Ph_nonneg (by linarith) q) (fun _ => sq_nonneg _) (a := c5 * e ^ 2) (b := c5 * e ^ 4)
      (G₀ := 4 * C' ^ 4 * e ^ 2 * 1 + 4 * C' ^ 4 * e ^ 2 * D₀) (M := MR) (by positivity) (by positivity) (by positivity) MR0
      (fun z z' => by rw [hc5, hΛ]; exact Ph_step N' hα hν hG z z') start j (fun i hi => hR i (mono' hi.le hj))
    refine it.trans (ENNReal.ofReal_le_ofReal ?_)
    have jT : (j : ℝ) * e ^ 2 ≤ T' := hj.trans (by rw [hT']; exact le_max_left _ _)
    calc exp (c5 * e ^ 2 * j) * (4 * C' ^ 4 * e ^ 2 * 1 + 4 * C' ^ 4 * e ^ 2 * D₀ + j * (c5 * e ^ 4) * MR)
        = exp (c5 * (j * e ^ 2)) * (4 * C' ^ 4 * (1 + D₀) + (j * e ^ 2) * c5 * MR) * e ^ 2 := by
          rw [show c5 * e ^ 2 * (j : ℝ) = c5 * (j * e ^ 2) by ring]; ring
      _ ≤ exp (c5 * T') * (4 * C' ^ 4 * (1 + D₀) + T' * c5 * MR) * e ^ 2 := by gcongr
      _ = M₂ * e ^ 2 := by rw [hM₂]
  -- the midpoints
  have hD : ∀ j : ℕ, (j : ℝ) * e ^ 2 ≤ T →
      ∫⁻ o, ENNReal.ofReal (dd h e (run (F1 s n K h c σ) o.1 o.2 j, run (F0 H n K m q₀ h c σ) o.1 o.2 j) ^ 2) ∂paths μ ν ≤ ENNReal.ofReal (M₃ * e ^ 2) := fun j hj => by
    refine (lin2 (a := 18 * C' ^ 4) (b := 18 * C' ^ 4 * e ^ 2) (by positivity) (by positivity) (fun o => Ph_nonneg (by linarith) _) (fun _ => sq_nonneg _) (by positivity) MR0
      (mP.comp (ms j)) (fun o => ?_) (hP j hj) (hR j hj)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hM₃]; ring)))
    obtain ⟨q, hq⟩ : ∃ q, q = (run (F1 s n K h c σ) o.1 o.2 j, run (F0 H n K m q₀ h c σ) o.1 o.2 j) := ⟨_, rfl⟩
    simp only [Function.comp, ← hq]
    have h1 := dd_le N' hα a2 q
    have h2 : ‖q.2.2‖ ^ 2 ≤ rr m h e q ^ 2 := (sz_pair N q).rv'.trans (by nlinarith [(sz_pair N q).r1])
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 18 * C' ^ 4 * e ^ 2 by positivity)
    linarith
  -- the velocities
  have hW : ∫⁻ o, ENNReal.ofReal (ww (run (F1 s n K h c σ) o.1 o.2 k, run (F0 H n K m q₀ h c σ) o.1 o.2 k)) ∂paths μ ν ≤ ENNReal.ofReal (M₄ * e ^ 2) := by
    have it := BigIter.iter_sub (ρ := ν.prod (stdGaussian E)) mF mF' (μ := μ) (G := ww) (R := fun q => dd h e q ^ 2 + e ^ 2 * rr m h e q ^ 2) ww_cont.measurable
      (mD.add (mR.const_mul _)) (fun _ => sq_nonneg _) (fun q => by positivity) (a := α / 2) (b := 500 * C' ^ 5) (G₀ := 0) (M := M₃ * e ^ 2 + e ^ 2 * MR) (by linarith)
      (by linarith) (by positivity) le_rfl (by positivity) (fun z z' => vel_step N' hα hν z z') (by simp [ww]) k (fun i hi => by
        refine (lin2 (a := 1) (b := e ^ 2) zero_le_one (sq_nonneg e) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (by positivity) MR0 (mD.comp (ms i)) (fun o => ?_)
          (hD i (mono' hi.le hk)) (hR i (mono' hi.le hk))).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [one_mul])))
        simp only [Function.comp, one_mul]; exact le_rfl)
    refine it.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hM₄]; ring
  refine (lin2 (a := 1) (b := 1) zero_le_one zero_le_one (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (by positivity) (by positivity) (mD.comp (ms k)) (fun o => ?_)
    (hD k hk) hW).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  simp only [Function.comp, one_mul, dd, ww]; exact le_rfl

/-- The theorem `rate` with the weaker bound `M √e`. -/
theorem close {C α T C₀ : ℝ} (α0 : 0 < α) : ∃ M, 0 ≤ M ∧ ∀ {B : Type u} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α →
    ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, k * e ^ 2 ≤ T →
    ∫⁻ o, ENNReal.ofReal ((‖mid h (run (F1 s n K h c σ) o.1 o.2 k) - mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k)‖ / e) ^ 2 +
      ‖(run (F1 s n K h c σ) o.1 o.2 k).2 - (run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 2) ∂paths μ ν ≤ ENNReal.ofReal (M * √e) := by
  obtain ⟨M, M0, r⟩ := rate.{u} (E := E) (C := C) (T := T) (C₀ := C₀) α0
  refine ⟨M, M0, fun N ν _ hν μ _ hμ k hk => (r N ν hν μ hμ k hk).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ M0))⟩
  exact le_sqrt_of_sq_le (by nlinarith [pow_le_one₀ N.e0.le N.e1 (n := 3), N.e0])

end RTS.BigPath
